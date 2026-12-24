/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: emergency services, voice fallback, 5G VN and QoS flow mobility
(clauses 4.13.4 to 4.14)
-/

namespace FiveGLean.TS23502.VoiceFallback

open FiveGLean.Spec

/-- UE and network capabilities at an emergency attempt. -/
structure EmergencyContext where
  fallbackSupportedByTa : Bool
  ueSupportsFallback : Bool
  deriving DecidableEq, Repr

/-- When the TA and RAT support Emergency Services Fallback and so does the UE, the
UE starts that procedure. -/
@[req "REQ-23502-4.13.4.1-002"]
def initiateFallback (c : EmergencyContext) : Bool :=
  c.fallbackSupportedByTa && c.ueSupportsFallback

/-- Procedures the network may trigger on an emergency QoS flow request. -/
inductive Fallback where
  | interRat
  | eps
  deriving DecidableEq, Repr

/-- At a QoS flow request for emergency services the network, when configured, may
trigger inter RAT fallback in 5GC or EPS fallback. -/
@[req "REQ-23502-4.13.4.1-003"]
def onEmergencyQosRequest (emergencyQosRequest configured : Bool) (triggered : Option Fallback) :
    Option Fallback :=
  if emergencyQosRequest && configured then triggered else none

/-- The AMF may indicate to NG-RAN a target core network that supports emergency
services: 5GC means inter RAT fallback, EPC inter system fallback. -/
@[req "REQ-23502-4.13.4.2-001"]
def targetCn (indicated : Option Fallback) (inEpc in5gc : Bool) : Option Fallback :=
  indicated.filter fun f =>
    match f with
    | .interRat => in5gc
    | .eps => inEpc

/-- Request sent after the redirection. -/
inductive MobilityRequest where
  | registration
  | trackingAreaUpdate
  deriving DecidableEq, Repr

/-- How the request says that the UE has user data pending. -/
inductive PendingDataIndication where
  | followOnRequest
  | activeFlag
  deriving DecidableEq, Repr

/-- A Registration request should carry Follow-on request and a Tracking Area
Update the active flag when the UE has user data pending. -/
@[req "REQ-23502-4.13.4.2-002"]
def pendingDataIndication (request : MobilityRequest) (userDataPending : Bool) :
    Option PendingDataIndication :=
  if userDataPending then
    match request with
    | .registration => some .followOnRequest
    | .trackingAreaUpdate => some .activeFlag
  else none

/-- An MME without emergency support should use what lets the emergency call
succeed, for example CS fallback after a combined update. -/
@[req "REQ-23502-4.13.4.2-003"]
def mmeFallback (supportsEmergency combinedUpdate : Bool) : Option String :=
  if supportsEmergency then some "PS emergency"
  else if combinedUpdate then some "CSFB" else none

/-- Target of a measurement report solicitation before a voice fallback. -/
inductive MeasurementTarget where
  | eutran
  | targetNgRan
  deriving DecidableEq, Repr

/-- A solicitation of measurement reports from one UE. -/
structure MeasurementSolicitation where
  ue : Nat
  target : MeasurementTarget
  deriving DecidableEq, Repr

/-- NG-RAN may solicit measurement reports from the UE with E-UTRAN as target. -/
@[req "REQ-23502-4.13.6.1-001" "REQ-23502-4.13.6.3-003"]
def solicitEutran (initiate : Bool) (ue : Nat) : Option MeasurementSolicitation :=
  if initiate then some ⟨ue, .eutran⟩ else none

/-- The source NG-RAN may solicit measurement reports from the UE with the target NG-RAN. -/
@[req "REQ-23502-4.13.6.2-001"]
def solicitTargetNgRan (initiate : Bool) (ue : Nat) : Option MeasurementSolicitation :=
  if initiate then some ⟨ue, .targetNgRan⟩ else none

/-- Moving an IMS voice session from non-3GPP to 5GS starts with a registration
over 3GPP access when the UE has none. -/
@[req "REQ-23502-4.13.6.3-001"]
def needsRegistration (registered3gpp : Bool) : Bool := !registered3gpp

/-- Inputs of the fallback decision. -/
structure FallbackInputs where
  ueCapable : Bool
  redirectionPossible : Bool
  n26 : Bool
  radioOk : Bool
  deriving DecidableEq, Repr

/-- NG-RAN may decide to trigger EPS or inter RAT fallback; its decision is taken
from the UE capability, the AMF indication, the network configuration and the
radio conditions. -/
@[req "REQ-23502-4.13.6.3-002"]
def fallbackDecision (decide : FallbackInputs → Option Fallback) (inputs : FallbackInputs) :
    Option Fallback :=
  decide inputs

/-- Side that holds the voice PDU session. -/
inductive VoiceSide where
  | non3gpp
  | ngRan
  deriving DecidableEq, Repr

/-- State of the transfer of the voice session. -/
structure VoiceTransfer where
  ongoing : Bool
  side : VoiceSide
  deriving DecidableEq, Repr

/-- If NG-RAN rejects the whole voice PDU session the SMF should stop the procedure
and keep the session on the non-3GPP side. -/
@[req "REQ-23502-4.13.6.3-004"]
def onRejection (rejectedEntirely : Bool) (transfer : VoiceTransfer) : VoiceTransfer :=
  if rejectedEntirely then ⟨false, .non3gpp⟩ else transfer

/-- Group-level N4 sessions of a 5G VN group. -/
structure GroupSessions where
  upfs : List Nat
  deriving DecidableEq, Repr

/-- With N19 forwarding the SMF creates a group-level N4 session in every UPF that
anchors sessions of the group. -/
@[req "REQ-23502-4.13.8.2.2-001" "REQ-23502-4.13.8.2.2-002"]
def createGroupSessions (n19 : Bool) (anchors : List Nat) : GroupSessions :=
  if n19 then ⟨anchors.eraseDups⟩ else ⟨[]⟩

/-- After the last session of the group on a UPF is released the SMF may delete the
group session there and release the N19 tunnels between it and the other UPFs. -/
@[req "REQ-23502-4.13.8.2.2-003"]
def onLastRelease (g : GroupSessions) (tunnels : List (Nat × Nat)) (upf remaining : Nat)
    (delete : Bool) : GroupSessions × List (Nat × Nat) :=
  if remaining == 0 && delete then
    (⟨g.upfs.filter (· != upf)⟩, tunnels.filter fun t => t.1 != upf && t.2 != upf)
  else (g, tunnels)

/-- When a UE address of the group is allocated or released the SMF may update the
rules for that address in the group-level session. -/
@[req "REQ-23502-4.13.8.2.2-004"]
def updateRules (update : Bool) (rules : List Nat) (address : Nat) (allocated : Bool) :
    List Nat :=
  if update then
    if allocated then address :: rules else rules.filter (· != address)
  else rules

/-- A RAN initiated QoS flow mobility request. -/
structure Mobility where
  anTunnel : Nat
  qfis : List Nat
  cell : Nat
  pscell : Option Nat
  deriving DecidableEq, Repr

/-- The location in the request holds the serving cell, with the PSCell under dual
connectivity. -/
@[req "REQ-23502-4.14.1-002"]
def request (tunnel cell : Nat) (dual : Bool) (pscell : Nat) (qfis : List Nat) : Mobility :=
  ⟨tunnel, qfis, cell, if dual then some pscell else none⟩

/-- AN Tunnel Info of a QoS flow mobility request. -/
structure AnTunnelInfo where
  endpoint : Nat
  qfis : List Nat
  deriving DecidableEq, Repr

/-- The AN Tunnel Info holds the new RAN endpoint for the flows whose AN Tunnel
Info is to be modified. -/
@[req "REQ-23502-4.14.1-001"]
def anTunnelInfo (newEndpoint : Nat) (flows : List (Nat × Bool)) : AnTunnelInfo :=
  ⟨newEndpoint, (flows.filter (·.2)).map (·.1)⟩

/-- The SMF answers with a failure when no requested flow was switched. -/
@[req "REQ-23502-4.14.1-003"]
def failed (m : Mobility) (switched : Nat → Bool) : Bool := !m.qfis.any switched

end FiveGLean.TS23502.VoiceFallback
