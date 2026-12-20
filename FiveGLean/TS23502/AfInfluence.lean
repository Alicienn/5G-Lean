/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502 clauses 4.3.6, 4.3.7 and 4.3.8: AF influence and UP deactivation

Small executable models of AF traffic influence through NEF, UDR and PCF, SMF
reconfiguration and notifications, selective UP connection deactivation, and
the AMF's selection of a network slice instance.
-/

namespace FiveGLean.TS23502

open FiveGLean.Spec

/-! ## AF request and NEF / UDR processing -/

/-- AF traffic influence information used by the policy and user-plane functions. -/
@[req "REQ-23502-4.3.6.1-001" "REQ-23502-4.3.6.1-002"
  "REQ-23502-4.3.6.1-003" "REQ-23502-4.3.6.1-004"
  "REQ-23502-4.3.6.1-008" "REQ-23502-4.3.6.1-012"]
structure AfInfluenceRequest where
  /-- AF transaction identifier. -/
  transaction : Nat
  /-- Target UE IP address, when the request names an individual UE. -/
  ueAddress : Option Nat := none
  /-- Whether the supplied UE address is private. -/
  privateAddress : Bool := false
  /-- An indication that the session uses HR-SBO. -/
  hrSbo : Bool := false
  /-- Subscriber identity supplied for an HR-SBO session. -/
  supi : Option Nat := none
  /-- HPLMN DNN and S-NSSAI context supplied for HR-SBO. -/
  hplmnContext : Option (Nat × Nat) := none
  /-- Target local access identifiers. -/
  dnais : List Nat := []
  /-- Optional routing profile identifiers. -/
  routingProfiles : List Nat := []
  /-- N6 traffic routing information is present. -/
  hasN6Routing : Bool := false
  /-- Service function chain identifiers. -/
  sfcIds : List Nat := []
  /-- Header handling control information. -/
  headerControl : Option Nat := none
  /-- Subscriptions to user-plane management events. -/
  eventSubscriptions : List Nat := []
  /-- Request N6 delay measurement. -/
  considerN6Delay : Bool := false
  /-- Notification target for the AF. -/
  notificationTarget : Option Nat := none
  deriving DecidableEq, Repr

/-- The NEF's classification and database state. -/
structure AfNefState where
  /-- Locally known HR-SBO status by UE address. -/
  hrSboAddresses : List Nat := []
  /-- Requests persisted in the UDR. -/
  udrRequests : List AfInfluenceRequest := []
  deriving DecidableEq, Repr

/-- Whether NEF assessment routes a private-address request through HR-SBO handling. -/
@[req "REQ-23502-4.3.6.1-005" "REQ-23502-4.3.6.1-006"]
def afIsHrSbo (s : AfNefState) (r : AfInfluenceRequest) : Bool :=
  r.hrSbo || (r.privateAddress && (r.ueAddress.any fun a => s.hrSboAddresses.contains a))

/-- Store an AF request in the UDR and return whether the request is HR-SBO. -/
@[req "REQ-23502-4.3.6.1-009" "REQ-23502-4.3.6.1-010"
  "REQ-23502-4.3.6.1-011" "REQ-23502-4.3.6.1-007"]
def afStoreRequest (s : AfNefState) (r : AfInfluenceRequest) : AfNefState × Bool :=
  ({ s with udrRequests := r :: s.udrRequests }, afIsHrSbo s r)

/-! ## PCF policy changes, SMF actions, and notifications -/

/-- User-plane actions derived from AF traffic influence. -/
structure AfUpPolicy where
  /-- The request arrived through NEF rather than directly at the PCF. -/
  receivedViaNef : Bool := false
  /-- Candidate DNAIs passed toward the user plane. -/
  dnais : List Nat := []
  /-- N6-LAN service function chain selection. -/
  sfcIds : List Nat := []
  /-- Header handling control installed at the UPF. -/
  headerControl : Option Nat := none
  /-- N6 delay measurement is enabled. -/
  measureN6Delay : Bool := false
  /-- AF event subscriptions retained by the policy. -/
  eventSubscriptions : List Nat := []
  /-- Notification target retained by the policy. -/
  notificationTarget : Option Nat := none
  deriving DecidableEq, Repr

/-- Convert AF influence data into PCF policy information and SMF user-plane policy. -/
@[req "REQ-23502-4.3.6.2-001" "REQ-23502-4.3.6.2-002"
  "REQ-23502-4.3.6.2-003" "REQ-23502-4.3.6.2-004"
  "REQ-23502-4.3.6.2-005" "REQ-23502-4.3.6.2-006"
  "REQ-23502-4.3.6.2-007" "REQ-23502-4.3.6.2-008"
  "REQ-23502-4.3.6.2-009" "REQ-23502-4.3.6.2-010"]
def afPolicyFromRequest (r : AfInfluenceRequest) : AfUpPolicy :=
  { dnais := r.dnais
    sfcIds := r.sfcIds
    headerControl := r.headerControl
    measureN6Delay := r.considerN6Delay
    eventSubscriptions := r.eventSubscriptions
    notificationTarget := r.notificationTarget }

/-- User-plane policy carrying service chaining and payload-header instructions. -/
@[req "REQ-23502-4.3.6.2-011" "REQ-23502-4.3.6.2-012"
  "REQ-23502-4.3.6.2-013" "REQ-23502-4.3.6.2-014"]
def afProvisionUpf (p : AfUpPolicy) : AfUpPolicy := p

/-- Application relocation information that may be returned by an AF. -/
structure AfRelocationReply where
  /-- Whether relocation was accepted. -/
  accepted : Bool
  /-- DNAI selected or suggested for the relocated application. -/
  targetDnai : Option Nat := none
  /-- Routing data for the target DNAI. -/
  routingData : Option Nat := none
  /-- Whether uplink buffering remains necessary. -/
  uplinkBuffering : Bool := false
  /-- Information for EAS IP replacement. -/
  easIpReplacement : Bool := false
  deriving DecidableEq, Repr

/-- Relocation state shared by direct and NEF-mediated AF notifications. -/
structure AfRelocationState where
  /-- The routing data attached to the original AF request. -/
  requestRouting : Option Nat := none
  /-- The currently active target DNAI. -/
  activeDnai : Option Nat := none
  /-- Candidate DNAIs, ordered by SMF preference. -/
  candidates : List Nat := []
  /-- Whether the AF has acknowledged an early or late notification. -/
  afAcknowledged : Bool := false
  /-- Whether uplink traffic is buffered toward the target DNAI. -/
  uplinkBuffered : Bool := false
  deriving DecidableEq, Repr

/-- Keep relocation routing information consistent across AF messages and move the UP path
only after an accepted reply and any required AF acknowledgement. -/
@[req "REQ-23502-4.3.6.3-001" "REQ-23502-4.3.6.3-002"
  "REQ-23502-4.3.6.3-003" "REQ-23502-4.3.6.3-004"
  "REQ-23502-4.3.6.3-005" "REQ-23502-4.3.6.3-006"
  "REQ-23502-4.3.6.3-007" "REQ-23502-4.3.6.3-008"
  "REQ-23502-4.3.6.3-009" "REQ-23502-4.3.6.3-010"
  "REQ-23502-4.3.6.3-011" "REQ-23502-4.3.6.3-012"
  "REQ-23502-4.3.6.3-013" "REQ-23502-4.3.6.3-014"
  "REQ-23502-4.3.6.3-015" "REQ-23502-4.3.6.3-016"
  "REQ-23502-4.3.6.3-017" "REQ-23502-4.3.6.3-018"
  "REQ-23502-4.3.6.3-019" "REQ-23502-4.3.6.3-020"
  "REQ-23502-4.3.6.3-021" "REQ-23502-4.3.6.3-022"
  "REQ-23502-4.3.6.3-023" "REQ-23502-4.3.6.3-024"
  "REQ-23502-4.3.6.3-025" "REQ-23502-4.3.6.3-026"
  "REQ-23502-4.3.6.3-027" "REQ-23502-4.3.6.3-028"
  "REQ-23502-4.3.6.3-029" "REQ-23502-4.3.6.3-030"
  "REQ-23502-4.3.6.3-031"]
def afRelocationReply (s : AfRelocationState) (r : AfRelocationReply)
    (waitForAck : Bool) : AfRelocationState :=
  let routingConsistent := r.routingData == s.requestRouting
  let canMove := r.accepted && routingConsistent && (!waitForAck || s.afAcknowledged)
  { s with
    activeDnai := if canMove then r.targetDnai else s.activeDnai
    uplinkBuffered := if r.accepted then r.uplinkBuffering else s.uplinkBuffered }

/-- Whether an AF request is sent directly to the PCF or through the NEF. -/
inductive AfRequestPath where
  /-- AF invokes the PCF policy authorization service directly. -/
  | directPcf
  /-- AF invokes the NEF, which stores the request and relays policy information. -/
  | viaNef
  deriving DecidableEq, Repr

/-- Handle PCF policy updates and derive the SMF's resulting UPF configuration. -/
@[req "REQ-23502-4.3.6.4-001" "REQ-23502-4.3.6.4-002"
  "REQ-23502-4.3.6.4-003" "REQ-23502-4.3.6.4-004"
  "REQ-23502-4.3.6.4-005" "REQ-23502-4.3.6.4-006"
  "REQ-23502-4.3.6.4-007" "REQ-23502-4.3.6.4-008"
  "REQ-23502-4.3.6.4-009"]
def afPcfPolicyUpdate (path : AfRequestPath) (r : AfInfluenceRequest) : AfUpPolicy :=
  let policy := afProvisionUpf (afPolicyFromRequest r)
  { policy with receivedViaNef := path == .viaNef }

/-- Actions for a V-SMF after an HR-SBO request is received. -/
structure AfHrSboAction where
  /-- Persist or refresh HR-SBO information at the L-PSA UPF. -/
  provideHomeContext : Bool
  /-- Reconfigure traffic routing based on stored traffic influence. -/
  reconfigureRoute : Bool
  /-- Notify AMF of the changed session context or target DNAI. -/
  notifyAmf : Bool
  deriving DecidableEq, Repr

/-- HR-SBO notifications trigger V-SMF route handling and AMF context notification. -/
@[req "REQ-23502-4.3.6.5.2-001" "REQ-23502-4.3.6.5.3-001"
  "REQ-23502-4.3.6.5.4-001" "REQ-23502-4.3.6.5.4-002"
  "REQ-23502-4.3.6.5.4-003" "REQ-23502-4.3.6.5.5-001"
  "REQ-23502-4.3.6.5.5-002"]
def afHrSboHandle (isHrSbo : Bool) (hasHomeContext : Bool) : AfHrSboAction :=
  { provideHomeContext := isHrSbo && hasHomeContext
    reconfigureRoute := true
    notifyAmf := true }

/-! ## CN-initiated selective UP connection deactivation -/

/-- Cause for considering a PDU session's UP connection for deactivation. -/
inductive AfDeactivateCause where
  /-- The UPF observed the configured inactivity interval. -/
  | inactivity
  /-- A handover rejected all QoS flows or setup failed. -/
  | handoverFailure
  /-- UE left an area in which the session is allowed. -/
  | areaExit
  /-- UE left the LADN service area. -/
  | ladnExit
  deriving DecidableEq, Repr

/-- State needed to decide and perform selective UP connection deactivation. -/
structure AfDeactivateState where
  /-- Always-on sessions do not request UPF inactivity reports. -/
  alwaysOn : Bool := false
  /-- The UPF is the N3 terminating point. -/
  upfAtN3 : Bool := true
  /-- Retain or discard the UPF's downlink data. -/
  discardDownlink : Bool := false
  /-- Stop subsequent Data Notification messages. -/
  suppressNotifications : Bool := false
  /-- The UE is currently in RRC inactive state. -/
  rrcInactive : Bool := false
  deriving DecidableEq, Repr

/-- Computed actions of the CN-initiated deactivation procedure. -/
structure AfDeactivateActions where
  /-- Configure the UPF to report inactivity. -/
  reportInactivity : Bool
  /-- Release the UPF's N3 terminating point. -/
  releaseN3Upf : Bool
  /-- Modify the adjacent UPF to remove tunnel information. -/
  modifyAdjacentUpf : Bool
  /-- Ask the UPF to discard downlink data and suppress notifications. -/
  discardAndSuppress : Bool
  /-- Request release of NG-RAN resources. -/
  releaseRanResources : Bool
  /-- NG-RAN specific signalling runs now (skipped while RRC inactive). -/
  ranSignalsNow : Bool
  deriving DecidableEq, Repr

/-- Selectively deactivate the UP connection and determine UPF and NG-RAN actions. -/
@[req "REQ-23502-4.3.7-001" "REQ-23502-4.3.7-002"
  "REQ-23502-4.3.7-003" "REQ-23502-4.3.7-004"
  "REQ-23502-4.3.7-005" "REQ-23502-4.3.7-006"
  "REQ-23502-4.3.7-007" "REQ-23502-4.3.7-008"]
def afDeactivateUp (s : AfDeactivateState) (cause : AfDeactivateCause)
    (releaseN3 : Bool) (ladnMovedOut : Bool) : AfDeactivateActions :=
  let shouldReleaseN3 := releaseN3 && s.upfAtN3
  let ladnDiscard := cause == .ladnExit && ladnMovedOut
  { reportInactivity := !s.alwaysOn
    releaseN3Upf := shouldReleaseN3
    modifyAdjacentUpf := shouldReleaseN3 || s.upfAtN3
    discardAndSuppress := ladnDiscard && (s.discardDownlink || s.suppressNotifications)
    releaseRanResources := true
    ranSignalsNow := !s.rrcInactive }

/-! ## Slice instance selection during establishment -/

/-- Result of AMF slice instance selection. -/
structure AfSliceSelection where
  /-- Selected network slice instance, if one is available. -/
  selectedInstance : Option Nat
  /-- Whether the related network slices were changed after no instance was found. -/
  changedSlices : Bool
  deriving DecidableEq, Repr

/-- Select a new slice instance via NSSF, or change related slices if none is available. -/
@[req "REQ-23502-4.3.8-001" "REQ-23502-4.3.8-002"]
def afSelectSliceInstance (available : List Nat) (changeRelatedSlices : Bool) : AfSliceSelection :=
  match available with
  | nsId :: _ => { selectedInstance := some nsId, changedSlices := false }
  | [] => { selectedInstance := none, changedSlices := changeRelatedSlices }

/-! ## Simple properties -/

/-- Stored AF requests are prepended to the UDR request list. -/
@[req "REQ-23502-4.3.6.1-009"]
theorem afStoreRequest_contains_new (s : AfNefState) (r : AfInfluenceRequest) :
    r ∈ (afStoreRequest s r).1.udrRequests := by
  simp [afStoreRequest]

/-- An always-on session never requests inactivity reporting. -/
@[req "REQ-23502-4.3.7-001"]
theorem af_always_on_no_inactivity_report (s : AfDeactivateState)
    (cause : AfDeactivateCause) (releaseN3 ladnMovedOut : Bool) (h : s.alwaysOn = true) :
    (afDeactivateUp s cause releaseN3 ladnMovedOut).reportInactivity = false := by
  simp [afDeactivateUp, h]

/-- An inactive RRC state defers the NG-RAN specific signaling exchange. -/
@[req "REQ-23502-4.3.7-008"]
theorem af_inactive_skips_ran_signaling (s : AfDeactivateState)
    (cause : AfDeactivateCause) (releaseN3 ladnMovedOut : Bool) (h : s.rrcInactive = true) :
    (afDeactivateUp s cause releaseN3 ladnMovedOut).ranSignalsNow = false := by
  simp [afDeactivateUp, h]

end FiveGLean.TS23502
