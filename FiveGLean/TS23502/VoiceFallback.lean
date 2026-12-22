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

/-- The UE follows the domain selection of TS 23.167 and, when the TA and RAT
support Emergency Services Fallback and so does the UE, starts that procedure. -/
@[req "REQ-23502-4.13.4.1-001" "REQ-23502-4.13.4.1-002"]
def initiateFallback (c : EmergencyContext) : Bool :=
  c.fallbackSupportedByTa && c.ueSupportsFallback

/-- Procedures the network may trigger on an emergency QoS flow request. -/
inductive Fallback where
  | interRat
  | eps
  deriving DecidableEq, Repr

/-- When configured the network may trigger inter RAT fallback in 5GC or EPS
fallback. -/
@[req "REQ-23502-4.13.4.1-003"]
def onEmergencyQosRequest (configured : Option Fallback) : Option Fallback := configured

/-- The AMF tells the RAN node the target core network according to where
emergency services are supported. -/
@[req "REQ-23502-4.13.4.2-001"]
def targetCn (inEpc in5gc : Bool) : Option Fallback :=
  if in5gc then some .interRat else if inEpc then some .eps else none

/-- Registration and TAU carry the follow-on request or active flag for pending
user data. -/
@[req "REQ-23502-4.13.4.2-002"]
def pendingDataFlag (dataPending : Bool) : Bool := dataPending

/-- An MME without emergency support should use what lets the emergency call
succeed, for example CS fallback after a combined update. -/
@[req "REQ-23502-4.13.4.2-003"]
def mmeFallback (supportsEmergency combinedUpdate : Bool) : Option String :=
  if supportsEmergency then some "PS emergency"
  else if combinedUpdate then some "CSFB" else none

/-- NG-RAN may request measurements including the target radio access before a
voice fallback. -/
@[req "REQ-23502-4.13.6.1-001" "REQ-23502-4.13.6.2-001" "REQ-23502-4.13.6.3-003"]
def solicitMeasurement (choose : Bool) (target : String) : Option String :=
  if choose then some target else none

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

/-- NG-RAN may trigger EPS or inter RAT fallback from UE capability, AMF
indication, network configuration and radio conditions. -/
@[req "REQ-23502-4.13.6.3-002"]
def fallbackDecision (i : FallbackInputs) : Option Fallback :=
  if !(i.ueCapable && i.radioOk) then none
  else if i.n26 || i.redirectionPossible then some .eps else some .interRat

/-- If NG-RAN rejects the whole voice session the SMF should stop and keep it on
non-3GPP access. -/
@[req "REQ-23502-4.13.6.3-004"]
def onRejection (rejectedEntirely : Bool) : Option String :=
  if rejectedEntirely then some "keep session on non-3GPP" else none

/-- Group-level N4 sessions of a 5G VN group. -/
structure GroupSessions where
  upfs : List Nat
  deriving DecidableEq, Repr

/-- With N19 forwarding the SMF creates a group-level N4 session in every UPF that
anchors sessions of the group. -/
@[req "REQ-23502-4.13.8.2.2-001" "REQ-23502-4.13.8.2.2-002"]
def createGroupSessions (n19 : Bool) (anchors : List Nat) : GroupSessions :=
  if n19 then ⟨anchors.eraseDups⟩ else ⟨[]⟩

/-- When the last session of the group on a UPF is released the SMF may delete its
group session and the N19 tunnels. -/
@[req "REQ-23502-4.13.8.2.2-003"]
def onLastRelease (g : GroupSessions) (upf remaining : Nat) (delete : Bool) : GroupSessions :=
  if remaining == 0 && delete then ⟨g.upfs.filter (· != upf)⟩ else g

/-- The N4 rules may be updated when a UE address in the group is allocated or
released. -/
@[req "REQ-23502-4.13.8.2.2-004"]
def updateRules (rules : List Nat) (address : Nat) (allocated : Bool) : List Nat :=
  if allocated then address :: rules else rules.filter (· != address)

/-- A RAN initiated QoS flow mobility request. -/
structure Mobility where
  anTunnel : Nat
  qfis : List Nat
  cell : Nat
  pscell : Option Nat
  deriving DecidableEq, Repr

/-- The request carries the new RAN tunnel endpoint for the moved flows and the
serving cell, with the PSCell under dual connectivity. -/
@[req "REQ-23502-4.14.1-001" "REQ-23502-4.14.1-002"]
def request (tunnel cell : Nat) (dual : Bool) (pscell : Nat) (qfis : List Nat) : Mobility :=
  ⟨tunnel, qfis, cell, if dual then some pscell else none⟩

/-- The SMF answers with a failure when no requested flow was switched. -/
@[req "REQ-23502-4.14.1-003"]
def failed (m : Mobility) (switched : Nat → Bool) : Bool := !m.qfis.any switched

end FiveGLean.TS23502.VoiceFallback
