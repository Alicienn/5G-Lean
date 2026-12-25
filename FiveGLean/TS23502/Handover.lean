/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: inter NG-RAN node handover (clause 4.9.1)

Executable model of the Xn based and N2 based handover decisions: network
selection indications, UE radio capability handling, PDU session and QoS flow
acceptance, data forwarding and the holding of signalling during handover.
-/

namespace FiveGLean.TS23502.Handover

open FiveGLean.Spec

/-- Why the source node triggers a handover. -/
inductive HandoverCause where
  | radio
  | load
  | service
  deriving DecidableEq, Repr

/-- Radio access of the target of a handover from NR. -/
inductive Target where
  | ngRan
  | eutra5gc
  deriving DecidableEq, Repr

/-- The handover targets that a source node may choose: always another NG-RAN node, and also
E-UTRA connected to 5GC for an NR source when a specific service (a voice QoS flow is one
example) is the trigger. -/
@[req "REQ-23502-4.9.1.1-001"]
def handoverTargetsAllowed (cause : HandoverCause) (sourceIsNr : Bool) : List Target :=
  if cause == .service && sourceIsNr then [.ngRan, .eutra5gc] else [.ngRan]

/-- An inter NG-RAN node handover procedure. -/
inductive Procedure where
  /-- Handover over the Xn reference point. -/
  | xn
  /-- Handover over the N2 reference point. -/
  | n2
  deriving DecidableEq, Repr

/-- The procedures of clause 4.9.1 usable between two nodes: the N2 based one also serves a
handover within one NG-RAN node. -/
@[req "REQ-23502-4.9.1.1-002"]
def proceduresFor (sourceNode targetNode : Nat) (xnAvailable : Bool) : List Procedure :=
  if sourceNode = targetNode then [.n2]
  else if xnAvailable then [.xn, .n2] else [.n2]

/-- Selected network indicated to the target. -/
structure Restrictions where
  selectedNetwork : Option Nat
  servingNid : Option Nat
  deriving DecidableEq, Repr

/-- The source node puts the new PLMN or SNPN ID in the Mobility Restriction
List when the serving network changes, and the serving NID, if available, for a
shared target node. -/
@[req "REQ-23502-4.9.1.2.1-001" "REQ-23502-4.9.1.2.1-002"]
def restrictions (serving selected : Nat) (targetShared : Bool) (nid : Option Nat) :
    Restrictions :=
  ⟨if serving = selected then none else some selected, if targetShared then nid else none⟩

/-- Handover state seen by another network function. -/
inductive HoState where
  | preparation
  | executing
  | completed
  | failed
  deriving DecidableEq, Repr

/-- A message towards the AMF is sent only once the handover completed or
failed. -/
@[req "REQ-23502-4.9.1.2.1-004" "REQ-23502-4.9.1.3.1-009"]
def maySendToAmf (s : HoState) : Bool := s == .completed || s == .failed

/-- A rejection of an N2 downlink procedure by the NG-RAN. -/
structure N2Rejection where
  /-- The rejected procedure. -/
  procedure : Nat
  /-- The rejection says that a handover is in progress. -/
  handoverInProgress : Bool
  deriving DecidableEq, Repr

/-- The N2 procedure that the AMF may reattempt: one rejected because of a handover, once that
handover completed or failed, while the AMF still serves the UE. -/
@[req "REQ-23502-4.9.1.2.1-003" "REQ-23502-4.9.1.3.1-005"]
def reattemptAfterHandover (rejection : N2Rejection) (s : HoState) (stillServing : Bool) :
    Option Nat :=
  if rejection.handoverInProgress && maySendToAmf s && stillServing then
    some rejection.procedure
  else none

/-- The sender re-attempts on a completion or failure message, or on expiry of the
guard timer, up to a configured number of times. -/
@[req "REQ-23502-4.9.1.2.1-005" "REQ-23502-4.9.1.3.1-010"]
def mayRetry (attempts limit : Nat) (outcomeSeen guardExpired : Bool) : Bool :=
  attempts < limit && (outcomeSeen || guardExpired)

/-- UE radio capability information available to the target node. -/
structure RadioCapability where
  id : Option Nat
  received : Option (List UInt8)
  stored : Option (List UInt8)
  deriving DecidableEq, Repr

/-- The source node may send the capabilities when it had to fetch them from the
AMF, within a configured size limit. -/
def sendCapability (hadToRetrieve : Bool) (limit : Nat) (cap : List UInt8) :
    Option (List UInt8) :=
  if hadToRetrieve then some (cap.take limit) else none

/-- When the source node had to fetch the capabilities from the AMF, it may also send some or all
of them to the target node, within the locally configured size limit. `amount` is how much of them
it chooses to send. -/
@[req "REQ-23502-4.9.1.2.2-001" "REQ-23502-4.9.1.3.2-005"]
def maySendCapability (hadToRetrieve sends : Bool) (amount limit : Nat) (cap : List UInt8) :
    Option (List UInt8) :=
  if hadToRetrieve && sends then some (cap.take (min amount limit)) else none

/-- Across PLMNs, if the target PLMN does not support the capability ID, the
source sends the capabilities and no ID. -/
@[req "REQ-23502-4.9.1.2.2-002"]
def interPlmnCapability (targetSupportsId : Bool) (id : Nat) (cap : List UInt8) :
    RadioCapability :=
  if targetSupportsId then ⟨some id, none, none⟩ else ⟨none, some cap, none⟩

/-- The target uses its locally stored capabilities for the ID, else asks the
core, and falls back to what the source sent. -/
@[req "REQ-23502-4.9.1.2.2-003" "REQ-23502-4.9.1.2.2-004" "REQ-23502-4.9.1.2.2-006"]
def usedCapability (c : RadioCapability) (fromCore : Option (List UInt8)) :
    Option (List UInt8) :=
  match c.id with
  | none => c.received
  | some _ => c.stored.orElse fun _ => fromCore.orElse fun _ => c.received

/-- The same selection for the N2 based handover at the T-RAN. -/
@[req "REQ-23502-4.9.1.3.2-013" "REQ-23502-4.9.1.3.2-014" "REQ-23502-4.9.1.3.2-016"]
def usedCapabilityN2 (c : RadioCapability) (fromAmf : Option (List UInt8)) :
    Option (List UInt8) :=
  usedCapability c fromAmf

/-- The request of the target node to the core network for the full capabilities of an ID that it
has not stored. -/
@[req "REQ-23502-4.9.1.2.2-005" "REQ-23502-4.9.1.3.2-015"]
def capabilityRequest (c : RadioCapability) : Option Nat :=
  match c.id, c.stored with
  | some i, none => some i
  | _, _ => none

/-- With an ID, no capabilities in the Source to Target container and none stored for the ID, the
T-RAN requests them from the T-AMF. -/
@[req "REQ-23502-4.9.1.3.2-012"]
def requiredCapabilityRequest (c : RadioCapability) : Option Nat :=
  match c.id, c.received, c.stored with
  | some i, none, none => some i
  | _, _, _ => none

/-- Without a capability ID the received capabilities are used. -/
theorem usedCapability_noId (r s f : Option (List UInt8)) :
    usedCapability ⟨none, r, s⟩ f = r := rfl

/-- Locally stored capabilities have priority over what the source sent. -/
theorem usedCapability_stored (i : Nat) (r f : Option (List UInt8)) (s : List UInt8) :
    usedCapability ⟨some i, r, some s⟩ f = some s := rfl

/-- The core is asked only when nothing is stored, and capabilities obtained from
the source are not cached for other UEs with the same ID. -/
@[req "REQ-23502-4.9.1.3.2-017" "REQ-23502-4.9.1.2.2-007"]
def cacheAfter (c : RadioCapability) (fromCore : Option (List UInt8)) : Option (List UInt8) :=
  c.stored.orElse fun _ => fromCore

/-- The source capabilities never enter the cache. -/
theorem cacheAfter_ignoresReceived (i : Nat) (r : Option (List UInt8)) :
    cacheAfter ⟨some i, r, none⟩ none = none := rfl

/-- Secondary RAT usage report sent during execution. -/
structure UsageReport where
  data : List Nat
  handoverFlag : Bool
  deriving DecidableEq, Repr

/-- The source node may report secondary RAT usage, only when configured and once
the target confirmed the handover (Xn) or when it has data (N2). -/
@[req "REQ-23502-4.9.1.2.2-009"]
def usageReport (configured confirmed : Bool) (data : List Nat) : Option UsageReport :=
  if configured && confirmed && !data.isEmpty then some ⟨data, true⟩ else none

/-- With secondary RAT usage reporting configured by the PLMN, the source node may provide the
report to the AMF during the handover execution, once the target confirmed the handover. -/
@[req "REQ-23502-4.9.1.2.2-008"]
def mayReportUsage (configured provides confirmed : Bool) (data : List Nat) :
    Option UsageReport :=
  if provides then usageReport configured confirmed data else none

/-- In the N2 based handover, the source node may report secondary RAT usage when the PLMN
configured it and it has data to report. -/
@[req "REQ-23502-4.9.1.3.3-002"]
def usageReportN2 (configured : Bool) (data : List Nat) : Option UsageReport :=
  if configured && !data.isEmpty then some ⟨data, true⟩ else none

/-- What the AMF does with a usage report. -/
inductive ReportHandling where
  /-- Buffer it and forward it later. -/
  | bufferThenForward
  /-- Forward it at once. -/
  | forwardNow
  deriving DecidableEq, Repr

/-- The Handover Flag makes the AMF buffer the report before it forwards it. -/
@[req "REQ-23502-4.9.1.2.2-010" "REQ-23502-4.9.1.3.3-003"]
def amfHandlesReport (r : UsageReport) : ReportHandling :=
  if r.handoverFlag then .bufferThenForward else .forwardNow

/-- One QoS flow of a PDU session offered to the target. -/
structure Flow where
  qfi : Nat
  accepted : Bool
  alternativeProfile : Option Nat
  gbrDelayCritical : Bool
  deriving DecidableEq, Repr

/-- A PDU session offered to the target. -/
structure Session where
  id : Nat
  flows : List Flow
  setupFails : Bool
  upSecurityPreferred : Bool
  securityUnfulfilled : Bool
  deriving DecidableEq, Repr

/-- Outcome of a PDU session at the target. -/
inductive Outcome where
  | switched
  | modified
  | rejected
  deriving DecidableEq, Repr

/-- The target rejects a session it cannot set up. When it cannot fulfil the user plane
security enforcement, it keeps a "Preferred" session and reports it as modified, and it
rejects the session if the value is "Required" (not preferred). -/
@[req "REQ-23502-4.9.1.2.2-013"]
def outcome (s : Session) : Outcome :=
  if s.setupFails || !s.flows.any (·.accepted) then .rejected
  else if s.securityUnfulfilled then
    (if s.upSecurityPreferred then .modified else .rejected)
  else .switched

/-- A session whose "Required" security the target cannot fulfil is never switched. -/
theorem outcome_required_security (s : Session) (h : s.securityUnfulfilled = true)
    (hr : s.upSecurityPreferred = false) : outcome s = .rejected := by
  unfold outcome
  split <;> simp [hr]

/-- A switched session has an accepted QoS flow and no unfulfilled security enforcement. -/
theorem outcome_switched (s : Session) (h : outcome s = .switched) :
    (∃ f ∈ s.flows, f.accepted = true) ∧ s.securityUnfulfilled = false := by
  unfold outcome at h
  split at h
  · cases h
  · rename_i h1
    split at h
    · split at h <;> cases h
    · rename_i h2
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false,
        List.any_eq_true] at h1
      exact ⟨h1.2, by simpa using h2⟩

/-- Whether the target NG-RAN puts a PDU Session in the PDU Sessions Rejected list: none of its
QoS flows is accepted, its slice is not supported, or a "Required" security enforcement cannot
be fulfilled. -/
@[req "REQ-23502-4.9.1.2.2-012"]
def inRejectedList (s : Session) (sliceSupported : Bool) : Bool :=
  !s.flows.any (·.accepted) || !sliceSupported ||
    (s.securityUnfulfilled && !s.upSecurityPreferred)

/-- Accepted flows listed in the Path Switch Request, each with the alternative
profile it fulfils. -/
@[req "REQ-23502-4.9.1.2.2-014" "REQ-23502-4.9.1.2.2-015" "REQ-23502-4.9.1.3.2-022"]
def acceptedFlows (s : Session) : List (Nat × Option Nat) :=
  (s.flows.filter (·.accepted)).map fun f => (f.qfi, f.alternativeProfile)

/-- Flows the SMF removes with a PDU Session Modification after the handover. -/
def flowsToRemove (s : Session) : List Nat := (s.flows.filter (!·.accepted)).map (·.qfi)

/-- A PDU Session Modification that the SMF initiates to remove QoS flows. -/
structure FlowRemovalModification where
  sessionId : Nat
  removedQfis : List Nat
  deriving DecidableEq, Repr

/-- Once the handover is completed, the SMF initiates a PDU Session Modification for a session
with flows that the target did not accept, to remove them. -/
@[req "REQ-23502-4.9.1.2.2-017" "REQ-23502-4.9.1.3.2-024"]
def modificationAfterHandover (handoverCompleted : Bool) (s : Session) :
    Option FlowRemovalModification :=
  if handoverCompleted && !(flowsToRemove s).isEmpty then some ⟨s.id, flowsToRemove s⟩ else none

/-- Every flow is either listed as accepted or removed. -/
theorem flows_partition (s : Session) :
    (acceptedFlows s).length + (flowsToRemove s).length = s.flows.length := by
  simp only [acceptedFlows, flowsToRemove, List.length_map]
  induction s.flows with
  | nil => rfl
  | cons f fs ih => cases h : f.accepted <;> simp [h] <;> omega

/-- With only one AN Tunnel Info for a session, the SMF may release the QoS flows that need
redundant transmission, by a PDU Session Modification after the handover. -/
@[req "REQ-23502-4.9.1.2.2-011" "REQ-23502-4.9.1.3.2-018"]
def redundantFlowsToRelease (redundantFlows : List Nat) (anTunnels : List Nat)
    (smfReleases : Bool) : List Nat :=
  if anTunnels.length == 1 && smfReleases then redundantFlows else []

/-- The AMF rejects the path switch when none of the requested sessions was switched. With
no session at all (an MBSR-UE, TS 23.501 clause 5.35A.3.4) there is nothing to fail. -/
def pathSwitchFails (ss : List Session) : Bool :=
  !ss.isEmpty && ss.all fun s => outcome s == .rejected

/-- The messages of the AMF to the target node that end a path switch without success. -/
inductive PathSwitchFailureToTarget where
  | n2PathSwitchRequestFailure
  deriving DecidableEq, Repr

/-- If none of the requested PDU Sessions was switched successfully, the AMF sends an N2 Path
Switch Request Failure message to the target NG-RAN. -/
@[req "REQ-23502-4.9.1.2.2-023"]
def pathSwitchFailureMessage (ss : List Session) : Option PathSwitchFailureToTarget :=
  if pathSwitchFails ss then some .n2PathSwitchRequestFailure else none

/-- The AMF may report a new GEO satellite ID to the SMF. -/
def geoSatelliteUpdate (geoBackhaul : Bool) (old new : Nat) : Option Nat :=
  if geoBackhaul && old != new then some new else none

/-- An AMF that knows by configuration that the UE is served over GEO satellite backhaul, when the
GEO Satellite ID needs to be updated to the SMF, may include the latest one. -/
@[req "REQ-23502-4.9.1.2.2-016"]
def mayIncludeGeoSatelliteId (awareOfGeoBackhaul updateNeeded includes : Bool) (latest : Nat) :
    Option Nat :=
  if awareOfGeoBackhaul && updateNeeded && includes then some latest else none

/-- What the SMF tells the UPF that originated a Data Notification about a PDU Session. -/
structure DataNotice where
  /-- The UPF. -/
  upf : Nat
  /-- The PDU Session. -/
  session : Nat
  /-- Discard downlink data. -/
  discard : Bool
  /-- Send no further Data Notification. -/
  stopNotifications : Bool
  deriving DecidableEq, Repr

/-- The SMF may tell the UPF that originated the Data Notification to discard downlink data
and/or to stop further Data Notification messages. -/
@[req "REQ-23502-4.9.1.2.2-018"]
def noticesToOriginatingUpf (origin : Option Nat) (sessions : List Nat)
    (discard stop : Bool) : List DataNotice :=
  match origin with
  | some u => if discard || stop then sessions.map fun s => ⟨u, s, discard, stop⟩ else []
  | none => []

/-- When source and target are in different IP domains the SMF may ask the UPF
for new CN tunnel information with the target network instance. -/
def cnTunnelRequest (sourceDomain targetDomain : Nat) : Option Nat :=
  if sourceDomain = targetDomain then none else some targetDomain

/-- A request of the SMF to the UPF for new CN Tunnel Info. -/
structure CnTunnelAllocationRequest where
  targetNetworkInstance : Nat
  deriving DecidableEq, Repr

/-- When the source and the target node are in different IP domains, the SMF may ask the UPF to
allocate new CN Tunnel Info and provides the target Network Instance. -/
@[req "REQ-23502-4.9.1.2.2-020"]
def mayAskCnTunnel (sourceDomain targetDomain : Nat) (asks : Bool) (targetNetworkInstance : Nat) :
    Option CnTunnelAllocationRequest :=
  if sourceDomain != targetDomain && asks then some ⟨targetNetworkInstance⟩ else none

/-- For accepted delay-critical GBR flows the SMF may update CN PDB and TSCAI, in
the response or in a separate modification. -/
def pdbUpdates (s : Session) : List Nat :=
  (s.flows.filter fun f => f.accepted && f.gbrDelayCritical).map (·.qfi)

/-- The dynamic CN PDB and TSCAI of one QoS flow, sent to the target node. -/
structure FlowPdbUpdate where
  qfi : Nat
  cnPdb : Nat
  tscai : Option Nat
  deriving DecidableEq, Repr

/-- For each accepted delay-critical GBR flow the SMF may update the dynamic CN PDB and TSCAI and
send them to the target node. `updateFor` gives the values of the flows it chooses to update. -/
@[req "REQ-23502-4.9.1.2.2-021"]
def pdbUpdatesToTarget (s : Session) (updateFor : Nat → Option (Nat × Option Nat)) :
    List FlowPdbUpdate :=
  (pdbUpdates s).filterMap fun q => (updateFor q).map fun u => ⟨q, u.1, u.2⟩

/-- Where the SMF puts the updated CN PDB and TSCAI. -/
inductive PdbUpdatePath where
  /-- In the `Nsmf_PDUSession_UpdateSMContext` response. -/
  | inResponse
  /-- In a separate PDU Session Modification procedure. -/
  | separateModification
  deriving DecidableEq, Repr

/-- The SMF updates CN PDB and TSCAI in the response or with a separate modification, as its
local configuration says. -/
@[req "REQ-23502-4.9.1.2.2-022"]
def pdbUpdatePath (s : Session) (configuredInResponse : Bool) : Option PdbUpdatePath :=
  if (pdbUpdates s).isEmpty then none
  else some (if configuredInResponse then .inResponse else .separateModification)

/-- The target node asks the AMF for the capabilities of an unknown ID from the
Path Switch Request Ack. -/
@[req "REQ-23502-4.9.1.2.2-024"]
def fetchCapability (idInAck : Option Nat) (known : List Nat) : Option Nat :=
  idInAck.filter fun i => !known.contains i

/-- After the handover the UE may start a Mobility Registration Update when a registration
trigger applies; only steps 1, 2, 3, 17 and 21 of clause 4.2.2.2.2 are then performed. -/
@[req "REQ-23502-4.9.1.2.2-025"]
def registrationStepsAfterHandover (triggers : List Nat) (ueInitiates : Bool) :
    Option (List Nat) :=
  if triggers.isEmpty || !ueInitiates then none else some [1, 2, 3, 17, 21]

/-- The user plane path through one I-UPF. -/
structure IUpfPath where
  /-- N3 tunnel: target NG-RAN node and I-UPF. -/
  n3 : Nat × Nat
  /-- N9 tunnel: I-UPF and PDU Session Anchor. -/
  n9 : Nat × Nat
  deriving DecidableEq, Repr

/-- With redundant transmission the SMF may select two I-UPFs and set up two N3 and two N9
tunnels between the target NG-RAN and the anchor. -/
@[req "REQ-23502-4.9.1.2.3-001"]
def iUpfPaths (redundant selectsTwo : Bool) (targetRan first second anchor : Nat) :
    List IUpfPath :=
  (if redundant && selectsTwo then [first, second] else [first]).map fun u =>
    ⟨(targetRan, u), (u, anchor)⟩

/-- Without IP connectivity between the UPFs and the target, the N2 based
handover is used instead of Xn. -/
@[req "REQ-23502-4.9.1.2.3-002" "REQ-23502-4.9.1.2.4-001"]
def useN2 (ipConnectivity : Bool) : Bool := !ipConnectivity

/-- Packet on the old user plane path. -/
inductive Packet where
  | data (n : Nat)
  | endMarker
  deriving DecidableEq, Repr

/-- After the switch the anchor sends end markers on each old N3 tunnel, which the
source node forwards to the target. -/
def oldPath (inFlight : List Nat) : List Packet := inFlight.map .data ++ [.endMarker]

/-- The end marker is the last packet of the old path. -/
theorem oldPath_endMarker (l : List Nat) : (oldPath l).getLast? = some .endMarker := by
  simp [oldPath]

/-- An end marker on one old N3 tunnel, forwarded by the source node. -/
structure EndMarkerRoute where
  /-- The N3 tunnel of the old path. -/
  oldTunnel : Nat
  /-- The node that the source NG-RAN forwards the marker to. -/
  forwardedTo : Nat
  deriving DecidableEq, Repr

/-- Right after the path switch, the PDU Session Anchor sends an end marker on each N3 tunnel of
the old path, and the source NG-RAN forwards it to the target NG-RAN. -/
@[req "REQ-23502-4.9.1.2.3-003" "REQ-23502-4.9.1.3.3-011"]
def endMarkersAfterSwitch (oldN3Tunnels : List Nat) (targetRan : Nat) : List EndMarkerRoute :=
  oldN3Tunnels.map fun t => ⟨t, targetRan⟩

/-- The SMF first moves the path on the other anchors, then asks the anchor to
send the end markers. -/
@[req "REQ-23502-4.9.1.2.4-002" "REQ-23502-4.9.1.3.3-010"]
def pathModificationOrder (anchors : List Nat) (marking : Nat) : List Nat :=
  anchors.filter (· != marking) ++ [marking]

/-- Source to target preparation data. -/
structure Preparation where
  dapsInfo : Bool
  timeBasedCho : Bool
  indirectForwarding : Bool
  deriving DecidableEq, Repr

/-- NTN NR adds a time based conditional handover trigger. -/
@[req "REQ-23502-4.9.1.3.1-001"]
def timeBasedTrigger (ntn : Bool) (now at_ : Nat) (condition : Bool) : Bool :=
  ntn && condition && at_ ≤ now

/-- A conditional handover with a time based trigger. -/
structure ChoConfig where
  /-- Candidate cell. -/
  candidateCell : Nat
  /-- Time of the trigger. -/
  triggerTime : Nat
  deriving DecidableEq, Repr

/-- For NTN NR, the source node may configure a conditional handover with a time based
trigger. -/
@[req "REQ-23502-4.9.1.3.2-003"]
def configureTimeBasedCho (ntnNr : Bool) (candidateCell triggerTime : Nat) : Option ChoConfig :=
  if ntnNr then some ⟨candidateCell, triggerTime⟩ else none

/-- The time based handover parameters of the Source to Target container, present when the time
based trigger is used. -/
@[req "REQ-23502-4.9.1.3.2-002"]
def containerChoParameters (configured : Option ChoConfig) : List Nat :=
  match configured with
  | some c => [c.candidateCell, c.triggerTime]
  | none => []

/-- Indirect forwarding may be used when no direct path exists. -/
@[req "REQ-23502-4.9.1.3.1-002"]
def forwardingIndirect (directPath : Bool) : Bool := !directPath

/-- DAPS information is sent only when source NG-RAN and source AMF support it. -/
@[req "REQ-23502-4.9.1.3.1-003" "REQ-23502-4.9.1.3.2-001"]
def dapsDrbs (ranSupports amfSupports : Bool) (drbs : List Nat) : List Nat :=
  if ranSupports && amfSupports then drbs else []

/-- The Handover Required message carries the selected network and all sessions
with active user plane, marking those requested for handover. -/
@[req "REQ-23502-4.9.1.3.1-004" "REQ-23502-4.9.1.3.2-004"]
def handoverRequired (selected : Nat) (active requested : List Nat) :
    Nat × List (Nat × Bool) :=
  (selected, active.map fun s => (s, requested.contains s))

/-- All active sessions are listed. -/
theorem handoverRequired_all (n : Nat) (a r : List Nat) :
    (handoverRequired n a r).2.map (·.1) = a := by
  simp [handoverRequired, Function.comp_def]

/-- On an AMF change the source AMF ends the other ongoing N2 procedures and
rejects new SMF requests with a temporary rejection cause; otherwise it pauses
non handover N2 procedures. -/
def amfOnN2Request (amfChanges inProgress : Bool) : String :=
  if !inProgress then "send"
  else if amfChanges then "rejectTemporarily"
  else "pause"

/-- Why the AMF rejects an N2 request of the SMF during a handover. -/
inductive SmfN2Rejection where
  /-- Temporarily rejected because a handover procedure is in progress. -/
  | temporarilyRejectedHandoverInProgress
  deriving DecidableEq, Repr

/-- An AMF that detects during the handover that the AMF needs to be changed rejects every SMF
initiated N2 request received since the handover procedure started, with that indication. -/
@[req "REQ-23502-4.9.1.3.1-008"]
def amfRejectSmfN2Request (amfNeedsChange receivedSinceHandoverStart : Bool) :
    Option SmfN2Rejection :=
  if amfNeedsChange && receivedSinceHandoverStart then
    some .temporarilyRejectedHandoverInProgress
  else none

/-- An N2 interface procedure of the AMF for the UE. -/
structure N2Procedure where
  /-- Identifier. -/
  id : Nat
  /-- It is part of the handover. -/
  handoverRelated : Bool
  deriving DecidableEq, Repr

/-- When the handover changes the serving AMF, the source AMF terminates every ongoing N2
procedure except the handover. -/
@[req "REQ-23502-4.9.1.3.1-006"]
def terminatedOnAmfChange (amfChanges : Bool) (ongoing : List N2Procedure) : List N2Procedure :=
  if amfChanges then ongoing.filter (!·.handoverRelated) else []

/-- What the AMF does with an N2 procedure around a handover. -/
inductive N2Handling where
  /-- Run it now. -/
  | run
  /-- Hold it. -/
  | pause
  /-- Not continued by this AMF. -/
  | drop
  deriving DecidableEq, Repr

/-- The AMF pauses non handover N2 procedures while a handover is ongoing (from Handover
Required to Handover Notify or Failure) and continues them afterwards if it still serves the
UE. -/
@[req "REQ-23502-4.9.1.3.1-007"]
def amfHandlesN2 (s : HoState) (stillServing : Bool) (p : N2Procedure) : N2Handling :=
  if p.handoverRelated then .run
  else match s with
    | .preparation | .executing => .pause
    | .completed | .failed => if stillServing then .run else .drop

/-- The Allowed and Partially Allowed NSSAI at the target AMF: determined from the HPLMN
S-NSSAIs that it received, or else obtained from the NSSF with those S-NSSAIs and the PLMN ID of
the SUPI. -/
@[req "REQ-23502-4.9.1.3.2-006"]
def targetAllowedNssai (hplmnSnssais : List Nat) (supiPlmn : Nat)
    (determine : Option (List Nat → List Nat × List Nat))
    (queryNssf : List Nat → Nat → List Nat × List Nat) : List Nat × List Nat :=
  match determine with
  | some f => f hplmnSnssais
  | none => queryNssf hplmnSnssais supiPlmn

/-- The service area restrictions that the source AMF may forward to the target AMF. -/
@[req "REQ-23502-4.9.1.3.2-007"]
def forwardedRestrictions (available : Option (List Nat)) (sourceForwards : Bool) :
    Option (List Nat) :=
  if sourceForwards then available else none

/-- The target AMF selects a PCF when none was received or the received one is not
used. -/
def selectPcf (received : Option Nat) (useIt : Bool) (select : Nat) : Nat :=
  match received with
  | some p => if useIt then p else select
  | none => select

/-- When no PCF ID was received from the source AMF, or the PCF it identifies is not used, the
target AMF may select a PCF. The result is the PCF it uses, if any. -/
@[req "REQ-23502-4.9.1.3.2-008"]
def mayReselectPcf (received : Option Nat) (receivedUsed selects : Bool) (selected : Nat) :
    Option Nat :=
  match received with
  | some p => if receivedUsed then some p else if selects then some selected else none
  | none => if selects then some selected else none

/-- The SMF adds the Direct Forwarding Path Availability indication when it
signalled that direct forwarding is available. -/
@[req "REQ-23502-4.9.1.3.2-009"]
def directPathIndication (directAvailable : Bool) : Option Bool :=
  if directAvailable then some true else none

/-- The lowest max delay indication among candidate sessions bounds the AMF wait
for the SMF responses. -/
@[req "REQ-23502-4.9.1.3.2-010"]
def amfWait (delays : List Nat) : Option Nat := delays.min?

/-- A 5G-GUTI with the AMF and the TAI for which it is valid. -/
structure Guti where
  /-- Value. -/
  value : Nat
  /-- AMF. -/
  amf : Nat
  /-- Tracking area. -/
  tai : Nat
  deriving DecidableEq, Repr

/-- The target AMF may allocate a 5G-GUTI valid for the UE in that AMF and the target TAI. -/
@[req "REQ-23502-4.9.1.3.2-011"]
def allocateTargetGuti (allocate : Bool) (value targetAmf targetTai : Nat) : Option Guti :=
  if allocate then some ⟨value, targetAmf, targetTai⟩ else none

/-- Additional N2 SM information for the target node. -/
structure TargetSmInfo where
  upIntegrity : Option Bool
  pduSetHandling : Bool
  forwardingTunnels : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- The N2 SM information may state whether integrity protection is performed and
PDU Set handling support; the target gives a forwarding address for each tunnel
it decides to set up. -/
@[req "REQ-23502-4.9.1.3.2-020" "REQ-23502-4.9.1.3.2-021"
  "REQ-23502-4.9.1.3.2-023"]
def targetSmInfo (upIntegrity : Option Bool) (pduSet : Bool) (tunnels : List Nat)
    (address : Nat → Nat) : TargetSmInfo :=
  ⟨upIntegrity, pduSet, tunnels.map fun t => (t, address t)⟩

/-- Everything the N2 SM information of the target NG-RAN may additionally include. -/
structure TargetAdditionalSmInfo where
  upIntegrity : Option Bool
  forwardingTunnels : List (Nat × Nat)
  alternativeQosReferences : List (Nat × Nat)
  qosFlowStatus : List (Nat × Bool)
  pduSetHandlingSupport : Option Bool
  deriving DecidableEq, Repr

/-- The N2 SM information may also include the UP integrity indication, the forwarding tunnel
information of each tunnel the target decided to set up (when a flow is subject to forwarding),
the fulfilled Alternative QoS Profile of the accepted flows, their status and the PDU Set Based
Handling support indication. -/
@[req "REQ-23502-4.9.1.3.2-019"]
def targetAdditionalSmInfo (upIntegrity : Option Bool) (someFlowForwarded : Bool)
    (tunnels : List Nat) (address : Nat → Nat) (acceptedFlows : List Nat)
    (fulfilledAlternative : Nat → Option Nat) (statusOf : Nat → Option Bool)
    (pduSetHandlingSupport : Option Bool) : TargetAdditionalSmInfo :=
  { upIntegrity := upIntegrity
    forwardingTunnels :=
      if someFlowForwarded then tunnels.map fun t => (t, address t) else []
    alternativeQosReferences :=
      acceptedFlows.filterMap fun q => (fulfilledAlternative q).map (q, ·)
    qosFlowStatus := acceptedFlows.filterMap fun q => (statusOf q).map (q, ·)
    pduSetHandlingSupport := pduSetHandlingSupport }

/-- The UPF of indirect forwarding: the SMF may use one that differs from the T-UPF or S-UPF, and
then selects it. -/
@[req "REQ-23502-4.9.1.3.2-025" "REQ-23502-4.9.1.3.2-026"]
def indirectForwardingUpf (current : Nat) (useOtherUpf : Bool) (candidates : List Nat) :
    Option Nat :=
  if useOtherUpf then candidates.find? (· != current) else some current

/-- The source node takes an alternative QoS profile reference into account when
deciding whether to proceed. -/
@[req "REQ-23502-4.9.1.3.3-001"]
def proceed (supports : Bool) (reference : Option Nat) (acceptable : Nat → Bool) : Bool :=
  match reference with
  | some r => !supports || acceptable r
  | none => true

/-- The source node may omit the report when no bearer keeps PDCP status. -/
@[req "REQ-23502-4.9.1.3.3-004"]
def mayOmitStatusTransfer (preservingBearers : List Nat) : Bool := preservingBearers.isEmpty

/-- Bearers or flows subject to forwarding are forwarded, directly or
indirectly, towards the target. -/
@[req "REQ-23502-4.9.1.3.3-005" "REQ-23502-4.9.1.3.3-006"]
def forwarded (subject : List Nat) (direct : Bool) : List (Nat × Bool) :=
  subject.map fun b => (b, direct)

/-- The source AMF supervises the release of source resources with a timer. -/
@[req "REQ-23502-4.9.1.3.3-007"]
def releaseSourceResources (elapsed timer : Nat) : Bool := timer ≤ elapsed

/-- The target AMF may skip slice authentication already recorded by the source
AMF, deciding itself about pending ones. -/
def runNssaa (status : Option Bool) (runPending : Bool) : Bool :=
  match status with
  | some _ => false
  | none => runPending

/-- The NSSAA status of an S-NSSAI received from the source AMF. -/
inductive SourceNssaaStatus where
  | succeeded
  | failed
  | pending
  deriving DecidableEq, Repr

/-- Based on the received status, the target AMF may decide to skip the NSSAA procedure (step 25 of
the Registration), and for a pending status whether to perform it. The result says whether it
performs the procedure. -/
@[req "REQ-23502-4.9.1.3.3-012"]
def performsNssaaStep (status : SourceNssaaStatus) (skips performsPending : Bool) : Bool :=
  match status with
  | .pending => performsPending
  | _ => !skips

/-- Execution steps 2a to 2c apply to the DRBs not subject to DAPS. -/
@[req "REQ-23502-4.9.1.3.3-013"]
def statusTransferDrbs (all daps : List Nat) : List Nat := all.filter fun d => !daps.contains d

/-- An N4 Session Modification after the handover. -/
structure N4Modification where
  /-- The UPF that receives it. -/
  upf : Nat
  /-- DL AN Tunnel Info of the target NG-RAN. -/
  dlAnTunnel : Nat
  deriving DecidableEq, Repr

/-- The SMF sends the DL AN Tunnel Info of the target NG-RAN to the new or re-allocated
intermediate UPF, and to the source UPF when no UPF is re-allocated. -/
@[req "REQ-23502-4.9.1.3.3-008" "REQ-23502-4.9.1.3.3-009"]
def n4AfterHandover (sUpf : Nat) (tUpf : Option Nat) (dlAnTunnel : Nat) : N4Modification :=
  ⟨tUpf.getD sUpf, dlAnTunnel⟩

/-- Why a source node cancels a handover. -/
inductive CancelReason where
  | timerExpiry
  | internalFailure
  | ueReturned
  deriving DecidableEq, Repr

/-- Before sending the Handover Command the source node may cancel with a
Handover Cancel to the source AMF, which releases the handover resources. -/
@[req "REQ-23502-4.9.1.4-001" "REQ-23502-4.9.1.4-003"]
def cancel (commandSent : Bool) (_reason : CancelReason) (resources : List Nat) :
    Option (List Nat) :=
  if commandSent then none else some (resources.filter fun _ => false)

/-- `Handover Cancel` to the source AMF. -/
structure HandoverCancel where
  /-- Why the source node cancels. -/
  reason : CancelReason
  /-- The source AMF. -/
  sourceAmf : Nat
  deriving DecidableEq, Repr

/-- The source node cancels a handover, for a timer expiry, an internal failure or a UE that
returned to the source cell, by sending Handover Cancel to the source AMF. -/
@[req "REQ-23502-4.9.1.4-002"]
def initiateCancel (commandSent : Bool) (reason : CancelReason) (sourceAmf : Nat) :
    Option HandoverCancel :=
  if commandSent then none else some ⟨reason, sourceAmf⟩

end FiveGLean.TS23502.Handover
