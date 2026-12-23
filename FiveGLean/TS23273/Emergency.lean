/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.273 clauses 6.9 and 6.10: non-3GPP access and emergency (network induced) location

The choice of the access type used to position a UE with non-3GPP access, the network
induced location request of an emergency session, the MT-LR of an emergency services
client and the continuity of the location of an emergency call over handover.

Main property: `access_follows_choice` (the procedure run is the one of the access selected),
`running_session_aborted` (the source AMF aborts a session still running after the
handover).
-/

namespace FiveGLean.TS23273.Emergency

open FiveGLean.Spec

/-! ## Access types (6.9.1) -/

/-- An access type of the UE. -/
inductive Access where
  | threeGpp | nonThreeGpp
  deriving DecidableEq, Repr

/-- The connectivity state per access type. -/
structure Connectivity where
  threeGppConnected : Bool
  nonThreeGppConnected : Bool
  deriving DecidableEq, Repr

/-- The LMF uses the access type the AMF provides, for an emergency session over non-3GPP
access, else it chooses one; for an MO-LR it may differ from the one selected by the UE. -/
@[req "REQ-23273-6.9.1-001" "REQ-23273-6.9.1-003" "REQ-23273-6.9.1-004"]
def positioningAccess (fromAmf : Option Access) (lmfChoice : Access) : Access :=
  fromAmf.getD lmfChoice

/-- For an MO-LR with a UE served by non-3GPP access, the AMF includes the connectivity state
per access type. -/
@[req "REQ-23273-6.9.1-002"]
def moLrConnectivity (c : Connectivity) : List (Access × Bool) :=
  [(.threeGpp, c.threeGppConnected), (.nonThreeGpp, c.nonThreeGppConnected)]

/-- When LPP is used and the UE has both accesses, the AMF chooses the access for the
message if the LMF did not; it may prefer the connected non-3GPP access to paging on 3GPP. -/
@[req "REQ-23273-6.9.1-005" "REQ-23273-6.9.1-006"]
def amfTransportAccess (lmfSelected : Option Access) (c : Connectivity) : Access :=
  match lmfSelected with
  | some a => a
  | none =>
    if !c.threeGppConnected && c.nonThreeGppConnected then .nonThreeGpp else .threeGpp

/-- In idle 3GPP with connected non-3GPP access, no paging is needed. -/
theorem prefers_connected (h : Connectivity) (h1 : h.threeGppConnected = false)
    (h2 : h.nonThreeGppConnected = true) : amfTransportAccess none h = .nonThreeGpp := by
  simp [amfTransportAccess, h1, h2]

/-- What the positioning obtains. -/
inductive Protocol where
  | nrppa | lpp
  deriving DecidableEq, Repr

/-- The sub-step of the common positioning procedure that runs, by protocol and access. -/
@[req "REQ-23273-6.9.1-007" "REQ-23273-6.9.1-008" "REQ-23273-6.9.1-009"
  "REQ-23273-6.9.1-010"]
def step : Protocol → Access → List String
  | .nrppa, .threeGpp => ["3b", "3c"]
  | .nrppa, .nonThreeGpp => ["3e"]
  | .lpp, .threeGpp => ["3a"]
  | .lpp, .nonThreeGpp => ["3d"]

/-- The sub-steps of 3GPP access never serve non-3GPP access, and conversely. -/
theorem access_follows_choice (p : Protocol) (s : String) (h : s ∈ step p .threeGpp) :
    s ∉ step p .nonThreeGpp := by
  cases p <;> simp [step] at h ⊢ <;> rcases h with rfl | rfl <;> simp

/-! ## Network induced location request (6.10.1) -/

/-- What may trigger the 5GC-NI-LR at the AMF. -/
inductive Trigger where
  | emergencyRegistration | emergencySession | satelliteVerification
  deriving DecidableEq, Repr

/-- The LMF step is mandatory to verify a UE location over NR satellite access, optional
otherwise. -/
def lmfStepMandatory (t : Trigger) : Bool := t == .satelliteVerification

/-- The DetermineLocation request of an NI-LR: correlation identifier, primary cells,
regulatory client indication, optional LPP, QoS, shapes and capability. -/
@[req "REQ-23273-6.10.1-001"]
structure NiLrRequest where
  correlationId : Nat
  primaryCell : Nat
  secondaryCell : Option Nat := none
  regulatoryClient : Bool := true
  lppSupported : Bool := false
  qosHorizontal : Option Nat := none
  shapes : List String := []
  ueCapability : Option String := none
  verifyLocation : Bool := false
  deriving Repr

/-- The AMF may ask the NWDAF for mobility analytics to help verify a location over
satellite. -/
@[req "REQ-23273-6.10.1-002"]
def wantsAnalytics (t : Trigger) (optIn : Bool) : Bool := t == .satelliteVerification && optIn

/-- The response of the LMF: estimate, its age and accuracy, optionally method and time. -/
@[req "REQ-23273-6.10.1-003"]
structure NiLrResponse where
  correlationId : Nat
  estimate : Int × Int
  ageSeconds : Nat
  accuracy : Nat
  method : Option String := none
  deriving Repr

/-- For an emergency service the GMLC forwards the location to the external emergency client,
or waits for its request. -/
@[req "REQ-23273-6.10.1-004"]
def gmlcForwards (clientRequested pushConfigured : Bool) : Bool :=
  clientRequested || pushConfigured

/-! ## Emergency MT-LR (6.10.2, 6.10.4, 6.10.5) -/

/-- The LRF may use the correlation information to retrieve data given earlier by the IMS
core or the AMF. -/
@[req "REQ-23273-6.10.2-001"]
def correlate (records : List (Nat × String)) (correlation : Nat) : Option String :=
  records.lookup correlation

/-- The identity by which an emergency UE may be located: SUPI, else PEI or GPSI. -/
inductive Identity where
  | supi (s : String) | pei (s : String) | gpsi (s : String)
  deriving DecidableEq, Repr

/-- The requests of the emergency chain carry the identity, the emergency client indication
and optionally QoS and shapes. -/
@[req "REQ-23273-6.10.2-002" "REQ-23273-6.10.2-003" "REQ-23273-6.10.2-004"]
structure EmergencyRequest where
  identity : Identity
  emergencyClient : Bool := true
  qosHorizontal : Option Nat := none
  shapes : List String := []
  deriving Repr

/-- The responses carry the estimate, its age and accuracy, optionally method and time, and
the correlation identifier between LMF and AMF. -/
@[req "REQ-23273-6.10.2-005" "REQ-23273-6.10.2-006"]
structure EmergencyResponse where
  estimate : Int × Int
  ageSeconds : Nat
  accuracy : Nat
  correlationId : Option Nat := none
  deriving Repr

/-- An emergency client may accept intermediate responses, with a maximum time; the GMLC and
the AMF forward that acceptance, the contact address and the reference number. -/
@[req "REQ-23273-6.10.4-001" "REQ-23273-6.10.4-002" "REQ-23273-6.10.4-003"]
structure Intermediate where
  accepted : Bool
  maxResponseTime : Nat
  gmlcContact : Option String := none
  lirReference : Option Nat := none
  deriving DecidableEq, Repr

/-- A request of one of several emergency clients. -/
structure ClientRequest where
  clientId : Nat
  maxResponseTime : Nat
  maxAge : Nat
  deriving DecidableEq, Repr

/-- The GMLC serves several emergency clients according to their profiles and request
parameters: a stored location answers those whose maximum age it meets. -/
@[req "REQ-23273-6.10.5-001"]
def answerFromStore (age : Nat) (rs : List ClientRequest) :
    List ClientRequest × List ClientRequest :=
  (rs.filter (fun r => decide (age ≤ r.maxAge)), rs.filter (fun r => decide (r.maxAge < age)))

/-- A stored location answers only clients that accept its age. -/
theorem stored_location_fresh (a : Nat) (rs : List ClientRequest) (r : ClientRequest)
    (h : r ∈ (answerFromStore a rs).1) : a ≤ r.maxAge := by
  simp [answerFromStore] at h
  exact h.2

/-! ## Location continuity of an emergency session over handover (6.10.3) -/

/-- Where an emergency UE is handed over. -/
inductive Target where
  | amf (id : String)
  | mme (id : String)
  deriving DecidableEq, Repr

/-- The state of the source side for one emergency session. -/
structure Session where
  lrfAssigned : Bool := true
  sourceGmlc : Option String := none
  /-- The location session at the source AMF is still running. -/
  locating : Bool := false
  /-- The UE still is served by the source AMF. -/
  atSource : Bool := true
  deriving DecidableEq, Repr

/-- The emergency session sets up an LRF and a source GMLC; later the LRF asks for the
current location, which starts a location session at the source AMF. -/
@[req "REQ-23273-6.10.3-001" "REQ-23273-6.10.3-002"]
def locate (s : Session) : Session := if s.atSource then { s with locating := true } else s

/-- A handover: a location session still running either terminates normally before the
handover completes, or the source AMF aborts it. The second component says it was aborted. -/
@[req "REQ-23273-6.10.3-003" "REQ-23273-6.10.3-004" "REQ-23273-6.10.3-005"]
def handover (s : Session) (finishedBefore : Bool) : Session × Bool :=
  ({ s with locating := false, atSource := false }, s.locating && !finishedBefore)

/-- After the handover no location session remains at the source. -/
theorem no_location_session_after_handover (s : Session) (b : Bool) :
    (handover s b).1.locating = false := rfl

/-- A running session that did not end by itself is aborted. -/
@[req "REQ-23273-6.10.3-005"]
theorem running_session_aborted (s : Session) (h : s.locating = true) :
    (handover s false).2 = true := by
  simp [handover, h]

/-- After the handover a new locate request at the source is not started. -/
theorem source_does_not_locate_again (s : Session) (b : Bool) :
    (locate (handover s b).1).locating = false := by
  simp [locate, handover]

/-- The source AMF may tell the source GMLC about the handover when it was not asked for a
location; the target AMF or MME may report to a GMLC on its side. -/
@[req "REQ-23273-6.10.3-006" "REQ-23273-6.10.3-007" "REQ-23273-6.10.3-009"]
inductive HandoverNotice where
  | sourceEventNotify (gmlc : String)
  | targetSubscriberReport (gmlc : String) (node : Target)
  | targetEventNotify (gmlc : String)
  deriving DecidableEq, Repr

/-- The notices after a handover to `t`: the target node determines its GMLC from
configuration. -/
def notices (s : Session) (t : Target) (locationAsked : Bool) (configured : String) :
    List HandoverNotice :=
  (if locationAsked then [] else (s.sourceGmlc.map .sourceEventNotify).toList) ++
    [match t with
     | .mme _ => .targetSubscriberReport configured t
     | .amf _ => .targetEventNotify configured]

/-- The target GMLC is determined from configuration. -/
@[req "REQ-23273-6.10.3-008"]
theorem target_gmlc_configured (s : Session) (t : Target) (b : Bool) (g : String) :
    ∃ n ∈ notices s t b g,
      n = .targetSubscriberReport g t ∨ n = .targetEventNotify g := by
  cases t with
  | amf a => exact ⟨.targetEventNotify g, by simp [notices], Or.inr rfl⟩
  | mme m => exact ⟨.targetSubscriberReport g (.mme m), by simp [notices], Or.inl rfl⟩

/-- The reconfiguration of LRF and GMLCs is outside 3GPP; if the LRF then needs the location
and control plane location is used on the target side, it asks through the target node. -/
@[req "REQ-23273-6.10.3-010" "REQ-23273-6.10.3-011"]
def lrfMtLr (controlPlaneTarget : Bool) (t : Target) : Option Target :=
  if controlPlaneTarget then some t else none

end FiveGLean.TS23273.Emergency
