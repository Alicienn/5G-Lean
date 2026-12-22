/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# UE Context Release at the releasing node (TS 36.423 clause 8.2.3)

The source eNB after a handover, and the SeNB or en-gNB after dual connectivity.
-/

namespace FiveGLean.TS36423.Mobility

/-- Who receives `UE CONTEXT RELEASE`. -/
inductive ReleasingNode where
  | sourceEnb
  | senb
  | enGnb
  deriving DecidableEq, Repr

/-- The state of the releasing node for the UE. -/
structure ReleaseState where
  radioResources : Bool := true
  /-- Packets buffered for forwarding. -/
  buffered : Nat := 0
  deriving DecidableEq, Repr

/-- The release frees radio and control plane resources, not the forwarding buffer. -/
@[req "REQ-36423-8.2.3.2-001" "REQ-36423-8.2.3.2-004" "REQ-36423-8.2.3.2-008"]
def onRelease (s : ReleaseState) : ReleaseState := { s with radioResources := false }

/-- Forwarding goes on while packets arrive from the EPC or the buffer is not empty. -/
@[req "REQ-36423-8.2.3.2-002" "REQ-36423-8.2.3.2-005" "REQ-36423-8.2.3.2-009"]
def forwardingContinues (s : ReleaseState) (arriving : Bool) : Bool :=
  arriving || decide (0 < s.buffered)

/-- The release does not stop the forwarding. -/
theorem forwarding_survives_release (s : ReleaseState) (a : Bool) :
    forwardingContinues (onRelease s) a = forwardingContinues s a := rfl

/-- What the node asks of a collocated L-GW. -/
structure LgwRequest where
  releaseSiptoPdn : Bool := false
  releaseLipaPdn : Bool := false
  deriving DecidableEq, Repr

/-- The L-GW releases that follow the release of the resources. -/
@[req "REQ-36423-8.2.3.2-003" "REQ-36423-8.2.3.2-006" "REQ-36423-8.2.3.2-007"]
def lgwRequest (node : ReleasingNode) (siptoLgw lipaLgw siptoDeactivation : Bool) :
    LgwRequest :=
  match node with
  | .sourceEnb => { releaseSiptoPdn := siptoLgw }
  | .senb => { releaseSiptoPdn := siptoLgw && siptoDeactivation, releaseLipaPdn := lipaLgw }
  | .enGnb => {}

/-- How much a release request with `UE Context Kept Indicator` frees. -/
inductive ReleaseScope where
  | everything
  | signallingOnly
  deriving DecidableEq, Repr

/-- With the indicator set, a SeNB or en-gNB that supports it releases only the UE-associated
signalling connection. -/
@[req "REQ-36423-8.2.3.2-011" "REQ-36423-8.2.3.2-012"]
def releaseScope (supported contextKept : Bool) : ReleaseScope :=
  if supported && contextKept then .signallingOnly else .everything

end FiveGLean.TS36423.Mobility
