/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38401.Flows.Common

/-!
# NR multicast and broadcast services (TS 38.401 clause 8.15)
-/

namespace FiveGLean.TS38401

/-! ## Broadcast session setup (8.15.1.1) -/

def broadcastSetup : Flow :=
  [ng .amf .cucp "BroadcastSessionSetupRequest",
   e1 .cucp .cuup "BCBearerContextSetupRequest", e1 .cuup .cucp "BCBearerContextSetupResponse",
   f1 .cucp .du "BroadcastContextSetupRequest", f1 .du .cucp "BroadcastContextSetupResponse",
   e1 .cucp .cuup "BCBearerContextModificationRequest",
   e1 .cuup .cucp "BCBearerContextModificationResponse",
   radio .du .ue "MCCH", ng .cucp .amf "BroadcastSessionSetupResponse",
   up .cuup .ue "MBS media stream"]

theorem broadcastSetup_response_after_du {t : List Msg} (h : accepts broadcastSetup t = true)
    (hr : (ng .cucp .amf "BroadcastSessionSetupResponse").msg ∈ t) :
    [(f1 .du .cucp "BroadcastContextSetupResponse").msg,
      (ng .cucp .amf "BroadcastSessionSetupResponse").msg].Sublist t :=
  before_of_precedes (f := broadcastSetup) (by decide) h hr

/-- A location dependent session may need one shared NG-U tunnel per area
session. -/
@[req "REQ-38401-8.15.1.1-001"]
def sharedNgUTunnels (locationDependent : Bool) (areaSessions : List Nat) : List (Option Nat) :=
  if locationDependent then areaSessions.map some else [none]

/-- The CU-UP may announce shared NG-U terminations; the CU-CP may ask for the
available or its own MRB configuration, and is told the applied one when they
differ. -/
@[req "REQ-38401-8.15.1.1-002" "REQ-38401-8.15.1.1-003"]
def sharedMrbConfig (useAvailable : Bool) (available requested : List Nat) :
    List Nat × Option (List Nat) :=
  let applied := if useAvailable then available else requested
  (applied, if requested = available then none else some applied)

/-- Resource efficiency in MOCN or multiple cell-ID broadcast: for a second
broadcast session with the same Associated Session ID, no second shared tunnel
is set up. -/
@[req "REQ-38401-8.15.1.1-005"]
def duSharedF1U (established : List Nat) (associatedSessionId : Nat) : Bool × List Nat :=
  if established.contains associatedSessionId then (false, established)
  else (true, associatedSessionId :: established)

/-- A second request with the same Associated Session ID establishes nothing. -/
theorem duSharedF1U_once (e : List Nat) (a : Nat) :
    (duSharedF1U (duSharedF1U e a).2 a).1 = false := by
  unfold duSharedF1U
  split <;> simp_all

/-- The CU-CP, or a shared DU, may also decide not to set up a second tunnel. -/
@[req "REQ-38401-8.15.1.1-004" "REQ-38401-8.15.1.1-006" "REQ-38401-8.15.1.1-007"]
def mayShareTunnel (sameAssociatedSession decide : Bool) : Bool := sameAssociatedSession && decide

/-! ## Multicast session context establishment (8.15.1.2) -/

def multicastSetup : Flow :=
  [radio .ue .amf "NAS multicast session join",
   e1 .cucp .cuup "MCBearerContextSetupRequest", e1 .cuup .cucp "MCBearerContextSetupResponse",
   ng .cucp .amf "DistributionSetupRequest", ng .amf .cucp "DistributionSetupResponse",
   e1 .cucp .cuup "MCBearerContextModificationRequest",
   e1 .cuup .cucp "MCBearerContextModificationResponse",
   f1 .cucp .du "MulticastContextSetupRequest", f1 .du .cucp "MulticastContextSetupResponse",
   f1 .cucp .du "UEContextModificationRequest", f1 .du .cucp "UEContextModificationResponse",
   f1 .du .cucp "MulticastDistributionSetupRequest",
   e1 .cucp .cuup "MCBearerContextModificationRequest",
   e1 .cuup .cucp "MCBearerContextModificationResponse",
   f1 .cucp .du "MulticastDistributionSetupResponse",
   rrc .du .ue "RRCReconfiguration", up .cuup .ue "MBS media stream"]

/-- The F1 multicast context may contain the MBS Area Session ID. -/
@[req "REQ-38401-8.15.1.2-001"]
def multicastContextAreaId (areaSessionId : Option Nat) : Option Nat := areaSessionId

@[req "REQ-38401-8.15.1.2-002"]
def multicastNgUTunnels := sharedNgUTunnels

@[req "REQ-38401-8.15.1.2-003" "REQ-38401-8.15.1.2-004"]
def multicastSharedMrbConfig := sharedMrbConfig

/-! ## MRB type reconfiguration and mobility (8.15.1.3, 8.15.2) -/

/-- The CU-CP may ask the DU for PTP retransmission resources. -/
@[req "REQ-38401-8.15.1.3-001"]
def mrbReconfiguration : Flow :=
  [f1 .du .cucp "UEContextModificationRequired", f1 .cucp .du "UEContextModificationConfirm"] ++
  optional [f1 .du .cucp "MulticastDistributionSetupRequest",
    e1 .cucp .cuup "MCBearerContextModificationRequest",
    e1 .cuup .cucp "MCBearerContextModificationResponse",
    f1 .cucp .du "MulticastDistributionSetupResponse"] ++
  dlRrc .cucp .du "RRCReconfiguration" ++ ulRrc .du .cucp "RRCReconfigurationComplete"

/-- The target DU sets up the requested PTP forwarding tunnel, if it supports
it. -/
@[req "REQ-38401-8.15.2.1-001"]
def ptpForwardingSetup (requested supported : Bool) : Flow :=
  if requested && supported then [f1 .tDu .tCucp "MulticastDistributionSetupRequest"] else []

end FiveGLean.TS38401
