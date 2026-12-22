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

/-- A handover can be triggered by radio conditions, load or a service such as
voice, for which an NR source may move to E-UTRA connected to 5GC. -/
@[req "REQ-23502-4.9.1.1-001"]
def targetFor (c : HandoverCause) (sourceIsNr voiceFlow : Bool) : Target :=
  if c == .service && sourceIsNr && voiceFlow then .eutra5gc else .ngRan

/-- The N2 based handover may also serve intra node handover. -/
@[req "REQ-23502-4.9.1.1-002"]
def n2Usable (_intraNode : Bool) : Bool := true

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

/-- The sender re-attempts on a completion or failure message, or on expiry of the
guard timer, up to a configured number of times. -/
@[req "REQ-23502-4.9.1.2.1-005" "REQ-23502-4.9.1.3.1-010"]
def mayRetry (attempts limit : Nat) (outcomeSeen guardExpired : Bool) : Bool :=
  attempts < limit && (outcomeSeen || guardExpired)

/-- An N2 procedure rejected because a handover is in progress may be re-attempted
by the AMF once the handover is over, while it still serves the UE. -/
@[req "REQ-23502-4.9.1.2.1-003" "REQ-23502-4.9.1.3.1-005"]
def mayReattemptN2 (s : HoState) (stillServing : Bool) : Bool :=
  maySendToAmf s && stillServing

/-- The MBSR-UE may hand over without any PDU session. -/
@[req "REQ-23502-4.9.1.2.1-006" "REQ-23502-4.9.1.3.1-011"]
def allowedSessionCount (mbsrUe : Bool) (sessions : Nat) : Bool := mbsrUe || 0 < sessions

/-- UE radio capability information available to the target node. -/
structure RadioCapability where
  id : Option Nat
  received : Option (List UInt8)
  stored : Option (List UInt8)
  deriving DecidableEq, Repr

/-- The source node may send the capabilities when it had to fetch them from the
AMF, within a configured size limit. -/
@[req "REQ-23502-4.9.1.2.2-001" "REQ-23502-4.9.1.3.2-005"]
def sendCapability (hadToRetrieve : Bool) (limit : Nat) (cap : List UInt8) :
    Option (List UInt8) :=
  if hadToRetrieve then some (cap.take limit) else none

/-- Across PLMNs, if the target PLMN does not support the capability ID, the
source sends the capabilities and no ID. -/
@[req "REQ-23502-4.9.1.2.2-002"]
def interPlmnCapability (targetSupportsId : Bool) (id : Nat) (cap : List UInt8) :
    RadioCapability :=
  if targetSupportsId then ⟨some id, none, none⟩ else ⟨none, some cap, none⟩

/-- The target uses its locally stored capabilities for the ID, else asks the
core, and falls back to what the source sent. -/
@[req "REQ-23502-4.9.1.2.2-003" "REQ-23502-4.9.1.2.2-004" "REQ-23502-4.9.1.2.2-005"
  "REQ-23502-4.9.1.2.2-006"]
def usedCapability (c : RadioCapability) (fromCore : Option (List UInt8)) :
    Option (List UInt8) :=
  match c.id with
  | none => c.received
  | some _ => c.stored.orElse fun _ => fromCore.orElse fun _ => c.received

/-- The same selection for the N2 based handover at the T-RAN. -/
@[req "REQ-23502-4.9.1.3.2-012" "REQ-23502-4.9.1.3.2-013" "REQ-23502-4.9.1.3.2-014"
  "REQ-23502-4.9.1.3.2-015"]
def usedCapabilityN2 (c : RadioCapability) (fromAmf : Option (List UInt8)) :
    Option (List UInt8) :=
  usedCapability c fromAmf

/-- Without a capability ID the received capabilities are used. -/
theorem usedCapability_noId (r s f : Option (List UInt8)) :
    usedCapability ⟨none, r, s⟩ f = r := rfl

/-- Locally stored capabilities have priority over what the source sent. -/
theorem usedCapability_stored (i : Nat) (r f : Option (List UInt8)) (s : List UInt8) :
    usedCapability ⟨some i, r, some s⟩ f = some s := rfl

/-- The core is asked only when nothing is stored, and capabilities obtained from
the source are not cached for other UEs with the same ID. -/
@[req "REQ-23502-4.9.1.3.2-016" "REQ-23502-4.9.1.3.2-017" "REQ-23502-4.9.1.2.2-007"]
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
@[req "REQ-23502-4.9.1.2.2-008" "REQ-23502-4.9.1.2.2-009" "REQ-23502-4.9.1.3.3-002"]
def usageReport (configured confirmed : Bool) (data : List Nat) : Option UsageReport :=
  if configured && confirmed && !data.isEmpty then some ⟨data, true⟩ else none

/-- With the Handover Flag the AMF buffers the report before forwarding it. -/
@[req "REQ-23502-4.9.1.2.2-010" "REQ-23502-4.9.1.3.3-003"]
def amfBuffers (r : UsageReport) : Bool := r.handoverFlag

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
@[req "REQ-23502-4.9.1.2.2-012" "REQ-23502-4.9.1.2.2-013"]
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

/-- Accepted flows listed in the Path Switch Request, each with the alternative
profile it fulfils. -/
@[req "REQ-23502-4.9.1.2.2-014" "REQ-23502-4.9.1.2.2-015" "REQ-23502-4.9.1.3.2-022"]
def acceptedFlows (s : Session) : List (Nat × Option Nat) :=
  (s.flows.filter (·.accepted)).map fun f => (f.qfi, f.alternativeProfile)

/-- Flows the SMF removes with a PDU Session Modification after the handover. -/
@[req "REQ-23502-4.9.1.2.2-017" "REQ-23502-4.9.1.3.2-024" "REQ-23502-4.9.1.2.2-011"
  "REQ-23502-4.9.1.3.2-018"]
def flowsToRemove (s : Session) : List Nat := (s.flows.filter (!·.accepted)).map (·.qfi)

/-- Every flow is either listed as accepted or removed. -/
theorem flows_partition (s : Session) :
    (acceptedFlows s).length + (flowsToRemove s).length = s.flows.length := by
  simp only [acceptedFlows, flowsToRemove, List.length_map]
  induction s.flows with
  | nil => rfl
  | cons f fs ih => cases h : f.accepted <;> simp [h] <;> omega

/-- The AMF rejects the path switch when none of the requested sessions was switched. With
no session at all (an MBSR-UE, TS 23.501 clause 5.35A.3.4) there is nothing to fail. -/
@[req "REQ-23502-4.9.1.2.2-023"]
def pathSwitchFails (ss : List Session) : Bool :=
  !ss.isEmpty && ss.all fun s => outcome s == .rejected

/-- The AMF may report a new GEO satellite ID to the SMF. -/
@[req "REQ-23502-4.9.1.2.2-016"]
def geoSatelliteUpdate (geoBackhaul : Bool) (old new : Nat) : Option Nat :=
  if geoBackhaul && old != new then some new else none

/-- The SMF may tell the UPF to discard data or stop data notifications for
sessions that leave. -/
@[req "REQ-23502-4.9.1.2.2-018"]
def notifyDiscard (rejected : List Nat) (discard : Bool) : List Nat :=
  if discard then rejected else []

/-- When source and target are in different IP domains the SMF may ask the UPF
for new CN tunnel information with the target network instance. -/
@[req "REQ-23502-4.9.1.2.2-019" "REQ-23502-4.9.1.2.2-020"]
def cnTunnelRequest (sourceDomain targetDomain : Nat) : Option Nat :=
  if sourceDomain = targetDomain then none else some targetDomain

/-- For accepted delay-critical GBR flows the SMF may update CN PDB and TSCAI, in
the response or in a separate modification. -/
@[req "REQ-23502-4.9.1.2.2-021" "REQ-23502-4.9.1.2.2-022"]
def pdbUpdates (s : Session) : List Nat :=
  (s.flows.filter fun f => f.accepted && f.gbrDelayCritical).map (·.qfi)

/-- The target node asks the AMF for the capabilities of an unknown ID from the
Path Switch Request Ack. -/
@[req "REQ-23502-4.9.1.2.2-024"]
def fetchCapability (idInAck : Option Nat) (known : List Nat) : Option Nat :=
  idInAck.filter fun i => !known.contains i

/-- The UE may start a mobility registration after the handover if a trigger of
clause 4.2.2.2.2 applies. -/
@[req "REQ-23502-4.9.1.2.2-025"]
def mayRegisterAfter (registrationTrigger : Bool) : Bool := registrationTrigger

/-- With redundant transmission the SMF may select two I-UPFs, each with its own
N3 and N9 tunnels. -/
@[req "REQ-23502-4.9.1.2.3-001"]
def intermediateUpfs (redundant : Bool) (a b : Nat) : List Nat :=
  if redundant then [a, b] else [a]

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
@[req "REQ-23502-4.9.1.2.3-003" "REQ-23502-4.9.1.3.3-011"]
def oldPath (inFlight : List Nat) : List Packet := inFlight.map .data ++ [.endMarker]

/-- The end marker is the last packet of the old path. -/
theorem oldPath_endMarker (l : List Nat) : (oldPath l).getLast? = some .endMarker := by
  simp [oldPath]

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
@[req "REQ-23502-4.9.1.3.1-001" "REQ-23502-4.9.1.3.2-003" "REQ-23502-4.9.1.3.2-002"]
def timeBasedTrigger (ntn : Bool) (now at_ : Nat) (condition : Bool) : Bool :=
  ntn && condition && at_ ≤ now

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
@[req "REQ-23502-4.9.1.3.1-006" "REQ-23502-4.9.1.3.1-007" "REQ-23502-4.9.1.3.1-008"]
def amfOnN2Request (amfChanges inProgress : Bool) : String :=
  if !inProgress then "send"
  else if amfChanges then "rejectTemporarily"
  else "pause"

/-- The target AMF determines the allowed slices from those received, else asks
the NSSF. -/
@[req "REQ-23502-4.9.1.3.2-006"]
def allowedNssai (received : Option (List Nat)) (askNssf : Unit → List Nat) : List Nat :=
  received.getD (askNssf ())

/-- Service area restrictions of the source AMF may be forwarded. -/
@[req "REQ-23502-4.9.1.3.2-007"]
def forwardRestrictions (available forward : Bool) : Bool := available && forward

/-- The target AMF selects a PCF when none was received or the received one is not
used. -/
@[req "REQ-23502-4.9.1.3.2-008"]
def selectPcf (received : Option Nat) (useIt : Bool) (select : Nat) : Nat :=
  match received with
  | some p => if useIt then p else select
  | none => select

/-- The SMF adds the Direct Forwarding Path Availability indication when it
signalled that direct forwarding is available. -/
@[req "REQ-23502-4.9.1.3.2-009"]
def directPathIndication (directAvailable : Bool) : Option Bool :=
  if directAvailable then some true else none

/-- The lowest max delay indication among candidate sessions bounds the AMF wait
for the SMF responses. -/
@[req "REQ-23502-4.9.1.3.2-010"]
def amfWait (delays : List Nat) : Option Nat := delays.min?

/-- The target AMF may allocate a new 5G-GUTI valid in the target TAI. -/
@[req "REQ-23502-4.9.1.3.2-011"]
def targetGuti (allocate : Bool) (old new : Nat) : Nat := if allocate then new else old

/-- Additional N2 SM information for the target node. -/
structure TargetSmInfo where
  upIntegrity : Option Bool
  pduSetHandling : Bool
  forwardingTunnels : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- The N2 SM information may state whether integrity protection is performed and
PDU Set handling support; the target gives a forwarding address for each tunnel
it decides to set up. -/
@[req "REQ-23502-4.9.1.3.2-019" "REQ-23502-4.9.1.3.2-020" "REQ-23502-4.9.1.3.2-021"
  "REQ-23502-4.9.1.3.2-023"]
def targetSmInfo (upIntegrity : Option Bool) (pduSet : Bool) (tunnels : List Nat)
    (address : Nat → Nat) : TargetSmInfo :=
  ⟨upIntegrity, pduSet, tunnels.map fun t => (t, address t)⟩

/-- Indirect forwarding may go through a UPF other than the T-UPF or S-UPF, in
which case the SMF selects it. -/
@[req "REQ-23502-4.9.1.3.2-025" "REQ-23502-4.9.1.3.2-026"]
def forwardingUpf (current : Nat) (other : Option Nat) : Nat := other.getD current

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

/-- UPF that receives the downlink tunnel information of the target node. -/
@[req "REQ-23502-4.9.1.3.3-008" "REQ-23502-4.9.1.3.3-009"]
def n4Target (sUpf : Nat) (tUpf : Option Nat) : Nat := tUpf.getD sUpf

/-- The target AMF may skip slice authentication already recorded by the source
AMF, deciding itself about pending ones. -/
@[req "REQ-23502-4.9.1.3.3-012"]
def runNssaa (status : Option Bool) (runPending : Bool) : Bool :=
  match status with
  | some _ => false
  | none => runPending

/-- Execution steps 2a to 2c apply to the DRBs not subject to DAPS. -/
@[req "REQ-23502-4.9.1.3.3-013"]
def statusTransferDrbs (all daps : List Nat) : List Nat := all.filter fun d => !daps.contains d

/-- Why a source node cancels a handover. -/
inductive CancelReason where
  | timerExpiry
  | internalFailure
  | ueReturned
  deriving DecidableEq, Repr

/-- Before sending the Handover Command the source node may cancel with a
Handover Cancel to the source AMF, which releases the handover resources. -/
@[req "REQ-23502-4.9.1.4-001" "REQ-23502-4.9.1.4-002" "REQ-23502-4.9.1.4-003"]
def cancel (commandSent : Bool) (_reason : CancelReason) (resources : List Nat) :
    Option (List Nat) :=
  if commandSent then none else some (resources.filter fun _ => false)

end FiveGLean.TS23502.Handover
