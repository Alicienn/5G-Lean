/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23502.Registration
import FiveGLean.TS23502.DeregConfig
import FiveGLean.TS23502.UeServiceRequest

/-!
# TS 23.502 clauses 4.2.2 and 4.2.3: rules stated with their choice and conditions

Rules that the procedure machines apply without stating them on their own: what a network
function may do, under which condition of the sentence, with the choice as an input.
-/

namespace FiveGLean.TS23502

open FiveGLean.Spec FiveGLean.TS23501

/-! ## Registration (clause 4.2.2.2.2) -/

/-- A UE that supports RACS and has a UE Radio Capability ID indicates it, and the request
is built as one that has a non-cleartext IE, whatever else the UE sends. -/
@[req "REQ-23502-4.2.2.2.2-035"]
theorem regRadioCapId_nonCleartext (s : RegUeState) (inp : RegUeBuildInput) (id : Nat)
    (hr : inp.ueMmCap.racs = true) (hid : s.ueRadioCapId = some id) :
    (ueBuildRegRequest s inp).2.ueRadioCapId = some id ∧
      (ueBuildRegRequest s inp).2.nasMessageContainer =
        registrationNasContainer (s.cm.get inp.access == .idle) s.hasValidNasSecCtx true
          inp.nonCleartextPayload := by
  simp [ueBuildRegRequest, regRadioCapIdIe, selectUeRadioCapIdForReq, hr, hid]

/-- The AMF may include the Slice Usage Policies, which exist only for a non-roaming UE that
indicated support and only for slices of the Configured NSSAI. -/
@[req "REQ-23502-4.2.2.2.2-109"]
def amfMayIncludeSliceUsagePolicies (includes : Bool) (cfg : RegAmfConfig) (req : RegRequest)
    (sub : RegSubscriptionData) : List RegSliceUsagePolicy :=
  if includes then amfSelectSliceUsagePolicies cfg req sub else []

/-- When some but not all of the TAIs received from the NG-RAN are forbidden, by subscription
or by operator policy, the AMF includes the forbidden ones in the Registration Accept. -/
@[req "REQ-23502-4.2.2.2.2-148"]
def amfForbiddenTaisForAccept (received : List TrackingArea)
    (bySubscription byOperator : TrackingArea → Bool) : List TrackingArea :=
  let forbidden := received.filter fun t => bySubscription t || byOperator t
  if forbidden.length < received.length then forbidden else []

/-! ## Deregistration (clauses 4.2.2.3.1 and 4.2.2.3.3) -/

/-- The network may initiate a deregistration when the registered PLMN of the UE is not
allowed to operate at its present location. -/
@[req "REQ-23502-4.2.2.3.1-001"]
def amfInitiatesLocationDereg (plmnAllowedHere initiates : Bool) :
    Option NetworkDeregTrigger :=
  if !plmnAllowedHere && initiates then some .plmnNotAllowedInLocation else none

/-- The AMF may explicitly deregister a CM-CONNECTED UE by sending a Deregistration Request
with the Deregistration type, the Access Type and the rejected S-NSSAIs with their causes. -/
@[req "REQ-23502-4.2.2.3.3-003"]
def amfMayExplicitlyDeregister (cm : DualCmState) (explicit : Bool)
    (deregType : NetworkDeregType) (target : AccessTarget) (rejected : List (Nat × Nat))
    (cause : Option NetworkDeregCause) (waitRange : Option Nat) : Option ProtocolMsg :=
  if explicit && hasConnectedTarget cm target then
    some (.networkDeregRequest deregType target rejected cause waitRange)
  else none

/-! ## Service Request (clause 4.2.3.2) -/

/-- Before steering the UE from 5GC the AMF should take into account the Preferred and
Supported Network Behaviour and the availability of EPC to the UE. How they weigh is the
AMF's policy. Nothing is rejected on this recommendation alone. -/
@[req "REQ-23502-4.2.3.2-009"]
def amfSteeringWeighed
    (policy : Option RegNetworkBehaviour → RegNetworkBehaviour → Bool → Bool)
    (preferred : Option RegNetworkBehaviour) (supported : RegNetworkBehaviour)
    (epcAvailable : Bool) : Bool :=
  policy preferred supported epcAvailable

/-- For a Service Request due to user data whose user plane activation failed for some
session, the network may take further actions, which the clause does not name. -/
@[req "REQ-23502-4.2.3.2-011"]
def furtherActionsAfterFailedActivation {α : Type} (m : SrMsg) (activated : List PduSession)
    (chosen : List α) : List α :=
  if (failedActivations m activated).isEmpty then [] else chosen

end FiveGLean.TS23502
