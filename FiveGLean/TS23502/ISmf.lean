/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: I-SMF and V-SMF insertion, change and removal (clause 4.23)

The mobility decisions of the SMF chain (anchor SMF, I-SMF or V-SMF), the local
PDU Session Anchors, and the access mobility of sessions with an intermediate SMF.
-/

namespace FiveGLean.TS23502.ISmf

open FiveGLean.Spec

/-- The session data that drive the SMF mobility decisions. -/
structure Session where
  hSupportsVsmfChange : Bool := true
  redundantOrTsc : Bool := false
  ladn : Bool := false
  roaming : Bool := false
  lomAllowed : Bool := false
  deriving DecidableEq, Repr

/-- Decision when the UE moves. -/
inductive Mobility where
  | keep
  | changeSmf
  | release
  deriving DecidableEq, Repr

/-- When a V-SMF change is needed and the H-SMF does not support it, the AMF does not
trigger the change but the release of the PDU Session. -/
@[req "REQ-23502-4.23.1-005"]
def onVsmfChange (changeNeeded : Bool) (s : Session) : Mobility :=
  if changeNeeded then (if s.hSupportsVsmfChange then .changeSmf else .release) else .keep

/-- Without H-SMF support no V-SMF change is ever triggered. -/
theorem no_vsmf_change_unsupported (n : Bool) (s : Session)
    (h : s.hSupportsVsmfChange = false) : onVsmfChange n s ≠ .changeSmf := by
  cases n <;> simp [onVsmfChange, h]

/-- A redundant or time sensitive session leaving the SMF service area may be
released after the mobility by local policy. -/
@[req "REQ-23502-4.23.1-006"]
def releaseAfterMove (s : Session) (leftArea localPolicyRelease : Bool) : Bool :=
  s.redundantOrTsc && leftArea && localPolicyRelease

/-- For an established non-roaming session, an I-SMF may be inserted, wherever the UE is
with respect to the SMF service area, when Local Offloading Management is allowed and the
UE is in its service area. -/
@[req "REQ-23502-4.23.1-007"]
def mayInsertForOffload (established : Bool) (s : Session) (inLomArea : Bool) : Bool :=
  established && !s.roaming && s.lomAllowed && inLomArea

/-- UE information the I-SMF holds. -/
structure UeInfo where
  location : Nat
  timeZone : Int
  rat : Nat
  access : Nat
  deriving DecidableEq, Repr

/-- Information sent by the I-SMF in a service request without I-SMF change. -/
structure UpActivate where
  location : Option Nat
  timeZone : Option Int
  rat : Option Nat
  access : Option Nat
  operationType : Option String
  deriving DecidableEq, Repr

/-- A value only when it changed. -/
def changedOnly {α : Type} [DecidableEq α] (old new : α) : Option α :=
  if old = new then none else some new

/-- In the update sent for a newly selected I-UPF, when the UE information changed and
the SMF needs to be told, the I-SMF may add the changed location, time zone, RAT type,
access type and the operation type "UP Activate". -/
@[req "REQ-23502-4.23.4.2-001"]
def upActivate (newIUpfSelected needsNotification include_ : Bool) (old new : UeInfo) :
    UpActivate :=
  if newIUpfSelected && needsNotification && include_ && old != new then
    ⟨changedOnly old.location new.location, changedOnly old.timeZone new.timeZone,
      changedOnly old.rat new.rat, changedOnly old.access new.access, some "UP Activate"⟩
  else ⟨none, none, none, none, none⟩

/-- Under dynamic PCC, a met trigger makes the SMF perform an SMF initiated SM Policy
Modification, in which the PCF may give an updated policy: (procedure, policy). -/
@[req "REQ-23502-4.23.4.2-002"]
def triggeredPolicyModification (dynamicPcc triggerMet : Bool) (pcfUpdate : Option Nat)
    (policy : Nat) : Option String × Nat :=
  if dynamicPcc && triggerMet then
    (some "SMF initiated SM Policy Modification", pcfUpdate.getD policy)
  else (none, policy)

/-- In an SMF initiated SM Policy Modification that the SMF performs, the PCF may provide
an updated policy. -/
@[req "REQ-23502-4.23.4.3-010" "REQ-23502-4.23.4.3-014"]
def pcfUpdatedPolicies (modification : Option (String × Nat)) (pcfUpdate : Option Nat)
    (policy : Nat) : Nat :=
  if modification.isSome then pcfUpdate.getD policy else policy

/-- With dynamic PCC and a subscribed PCF, the SMF may report the new location by an SMF
initiated SM Policy Modification. -/
@[req "REQ-23502-4.23.4.3-009"]
def locationNotification (dynamicPcc pcfSubscribed initiate : Bool) (location : Nat) :
    Option (String × Nat) :=
  if dynamicPcc && pcfSubscribed && initiate then
    some ("SMF initiated SM Policy Modification", location)
  else none

/-- On I-SMF removal with dynamic PCC, the SMF may report the new location to the PCF by
an SMF initiated SM Policy Modification. -/
@[req "REQ-23502-4.23.4.3-013"]
def removalLocationNotification (dynamicPcc initiate : Bool) (location : Nat) :
    Option (String × Nat) :=
  if dynamicPcc && initiate then some ("SMF initiated SM Policy Modification", location)
  else none

/-- The AMF includes the UE Time Zone when it changed since last reported. -/
@[req "REQ-23502-4.23.4.3-001" "REQ-23502-4.23.4.3-004"]
def reportedTimeZone (last current : Int) : Option Int := changedOnly last current

/-- On an I-SMF change the SMF replaces the SM Context ID at the I-SMF. -/
@[req "REQ-23502-4.23.4.3-002"]
def replaceContextId (stored : Option Nat) (new : Nat) : Option Nat :=
  stored.map fun _ => new

/-- LADN sessions do not survive an I-SMF insertion. -/
@[req "REQ-23502-4.23.4.3-003" "REQ-23502-4.23.7.3.3-001" "REQ-23502-4.23.11.2-004"]
def releaseAfterInsertion (s : Session) (inserted : Bool) : Bool := inserted && s.ladn

/-- When the service area of the PSA does not cover the UE, the SMF selects a new I-UPF
from the S-NSSAI and the UE location. -/
@[req "REQ-23502-4.23.4.3-005"]
def selectNewIUpf (psaCovers : Bool) (select : Nat → Nat → Option Nat) (snssai location : Nat) :
    Option Nat :=
  if psaCovers then none else select snssai location

/-- With no new I-UPF, the SMF may modify the N4 session of the PSA to allocate its UL N3
tunnel endpoints. -/
@[req "REQ-23502-4.23.4.3-006"]
def allocatePsaN3 (newIUpf : Option Nat) (initiate : Bool) : Option (String × String) :=
  if newIUpf.isNone && initiate then
    some ("N4 Session Modification", "allocate UL N3 tunnel endpoints of PSA")
  else none

/-- With no new I-UPF and a forwarding indication, the PSA begins to buffer downlink data
from N6. -/
@[req "REQ-23502-4.23.4.3-007"]
def psaBuffersN6 (newIUpf : Option Nat) (forwardingIndication : Bool) : Bool :=
  newIUpf.isNone && forwardingIndication

/-- The SMF may select an I-UPF by the UPF selection criteria. -/
@[req "REQ-23502-4.23.11.4-001"]
def selectIUpf (select : Bool) (meetsCriteria : Nat → Bool) (upfs : List Nat) : Option Nat :=
  if select then upfs.find? meetsCriteria else none

/-- The AMF forwards the N2 SM information of each PDU Session to its new I-SMF. -/
@[req "REQ-23502-4.23.4.3-008" "REQ-23502-4.23.4.3-012"]
def forwardN2 (info : List (Nat × List UInt8)) (newSmf : Nat → Option Nat) :
    List (Nat × List UInt8) :=
  info.filterMap fun (id, b) => (newSmf id).map fun smf => (smf, b)

/-- On updated PCC rules the SMF may modify the N4 session of the PSA based on them:
(procedure, UPF, updated rules). -/
@[req "REQ-23502-4.23.4.3-011"]
def n4AfterPccUpdate (updatedRules : Option (List Nat)) (initiate : Bool) :
    Option (String × String × List Nat) :=
  updatedRules.bind fun rules =>
    if initiate then some ("N4 Session Modification", "UPF (PSA)", rules) else none

/-- With an I-SMF selected, a redundant or time sensitive session may be rejected by
local policy. -/
@[req "REQ-23502-4.23.5.1-002"]
def acceptWithISmf (s : Session) (rejectByPolicy : Bool) : Bool :=
  !(s.redundantOrTsc && rejectByPolicy)

/-- QoS monitoring received by the I-SMF in Nsmf_PDUSession_Update Request. -/
structure MonitoringRequest where
  indication : Bool
  policy : Option Nat
  frequency : Option Nat
  deriving DecidableEq, Repr

/-- The QoS Monitoring indication and reporting frequency the I-SMF puts in the N2 SM
message to the 5G AN. -/
@[req "REQ-23502-4.23.5.3-001"]
def n2Monitoring (r : MonitoringRequest) : Option (String × Option Nat) :=
  if r.indication then some ("QoS Monitoring indication", r.frequency) else none

/-- The I-SMF gives a received QoS monitoring policy also to the I-UPF, for GTP-U path
monitoring. -/
@[req "REQ-23502-4.23.5.3-002"]
def iUpfMonitoring (r : MonitoringRequest) : Option (Nat × Option Nat) :=
  r.policy.map fun p => (p, r.frequency)

/-- The I-SMF forwards every monitoring report of the I-UPF to the SMF. -/
@[req "REQ-23502-4.23.5.3-003"]
def reportsToSmf (fromIUpf : List Nat) : List (String × Nat) :=
  fromIUpf.map fun report => ("SMF", report)

/-- The PCF sends to the SMF the PCC rules, which may include DNAIs:
((sender, receiver, service operation), (rule, DNAIs)). -/
@[req "REQ-23502-4.23.5.4-001"]
def pccRuleNotification (rules : List (Nat × List Nat)) :
    (String × String × String) × List (Nat × List Nat) :=
  (("PCF", "SMF", "Npcf_SMPolicyControl_UpdateNotify"), rules)

/-- From the received DNAIs the SMF may subscribe at the AMF to UE mobility into and out of
their areas of interest. -/
@[req "REQ-23502-4.23.5.4-002"]
def mobilitySubscription (received : List Nat) (areaOf : Nat → Nat) (subscribe : Bool) :
    Option (String × List Nat) :=
  if subscribe && !received.isEmpty then some ("AMF", received.map areaOf) else none

/-- The DNAIs applicable to the current UE location, possibly restricted to the common
DNAI. -/
@[req "REQ-23502-4.23.5.4-003"]
def targetDnais (dnais : List Nat) (applicable : Nat → Bool) (common : Option Nat) : List Nat :=
  (dnais.filter applicable).filter fun d => common.all (· == d)

/-- The SMF may then decide a target DNAI among them. -/
@[req "REQ-23502-4.23.5.4-004"]
def decideDnai (choice : Option Nat) (targets : List Nat) : Option Nat :=
  choice.filter targets.contains

/-- Target DNAI information sent towards the AMF. -/
structure TargetDnaiInfo where
  ismfChangeExpected : Bool
  dnai : Option Nat
  deriving DecidableEq, Repr

/-- It tells that I-SMF selection or removal is expected and may include a target DNAI. -/
@[req "REQ-23502-4.23.5.4-005"]
def targetDnaiInfo (dnai : Option Nat) : TargetDnaiInfo := ⟨true, dnai⟩

/-- The target I-SMF reuses the downlink tunnel information of the RAN node received
from the old I-SMF or SMF. -/
@[req "REQ-23502-4.23.5.4-006"]
def ranTunnel (received : Option Nat) (fresh : Nat) : Nat := received.getD fresh

/-- The I-SMF indicates a possible UP path change to the SMF, which responds: for the request and
the response, (sender, receiver, message). -/
@[req "REQ-23502-4.23.6.3-001"]
def upPathChangeIndication (pathMayChange : Bool) :
    Option ((String × String × String) × (String × String × String)) :=
  if pathMayChange then
    some (("I-SMF", "SMF", "Nsmf_PDUSession_Update Request"),
      ("SMF", "I-SMF", "Nsmf_PDUSession_Update Response"))
  else none

/-- With early notification requested, the SMF may wait for instructions of the AF. -/
@[req "REQ-23502-4.23.6.3-002"]
def mayWaitForAf (earlyNotificationRequested wait : Bool) : Bool :=
  earlyNotificationRequested && wait

/-- An end marker sent by the PSA on a tunnel of the old path. -/
structure EndMarker where
  tunnel : Nat
  forwardedBy : String
  to : String
  deriving DecidableEq, Repr

/-- Once the path is switched, the PSA sends one or more end markers on each N3 or N9
tunnel of the old path, and the source NG-RAN forwards them to the target NG-RAN. -/
@[req "REQ-23502-4.23.7.2.3-001" "REQ-23502-4.23.7.3.3-002" "REQ-23502-4.23.11.2-001"
  "REQ-23502-4.23.11.2-002"]
def endMarkers (switched : Bool) (oldTunnels : List Nat) (extra : Nat) : List EndMarker :=
  if switched then
    oldTunnels.flatMap fun t => List.replicate (extra + 1) ⟨t, "source NG-RAN", "target NG-RAN"⟩
  else []

/-- Every old tunnel gets an end marker. -/
theorem endMarkers_cover (ts : List Nat) (n t : Nat) (h : t ∈ ts) :
    ⟨t, "source NG-RAN", "target NG-RAN"⟩ ∈ endMarkers true ts n := by
  simp only [endMarkers, ↓reduceIte, List.mem_flatMap, List.mem_replicate]
  exact ⟨t, h, Nat.succ_ne_zero n, rfl⟩

/-- The same end markers when the I-SMF is removed in an Xn handover. -/
@[req "REQ-23502-4.23.11.4-002" "REQ-23502-4.23.11.4-003"]
def endMarkersOnRemoval (switched : Bool) (oldTunnels : List Nat) (extra : Nat) :
    List EndMarker :=
  endMarkers switched oldTunnels extra

/-- Indirect forwarding may go through another UPF than the one involved (Target I-UPF,
Source I-UPF or PSA), which the SMF or I-SMF then selects. -/
@[req "REQ-23502-4.23.7.3.2-001" "REQ-23502-4.23.7.3.2-002" "REQ-23502-4.23.7.3.2-006"]
def forwardingUpf (useOther : Bool) (involved : Nat) (upfs : List Nat) : Option Nat :=
  if useOther then upfs.find? (· != involved) else some involved

/-- The same choice by the SMF around the PSA and on I-SMF removal. -/
@[req "REQ-23502-4.23.7.3.2-003" "REQ-23502-4.23.7.3.2-004" "REQ-23502-4.23.7.3.2-005"]
def smfForwardingUpf (useOther : Bool) (involved : Nat) (upfs : List Nat) : Option Nat :=
  forwardingUpf useOther involved upfs

/-- By local configuration, the SMF may update the CN PDB in the response or by a separate
PDU Session Modification: (PDB, how). -/
@[req "REQ-23502-4.23.11.2-003" "REQ-23502-4.23.11.3-002" "REQ-23502-4.23.11.4-004"]
def updatePdb (update inResponse : Bool) (pdb : Nat) : Option (Nat × String) :=
  if update then some (pdb, if inResponse then "response" else "PDU Session Modification")
  else none

/-- DNAI lists between SMF and I-SMF. -/
structure DnaiState where
  supported : List Nat
  ofInterest : List Nat
  deriving DecidableEq, Repr

/-- The SMF may at any time provide or update the DNAIs of interest, based on the
list supported by the I-SMF. -/
@[req "REQ-23502-4.23.9.0-001" "REQ-23502-4.23.11.3-001"]
def updateInterest (s : DnaiState) (pccDnais : List Nat) : DnaiState :=
  { s with ofInterest := pccDnais.filter (s.supported.contains ·) }

/-- Only supported DNAIs are of interest. -/
theorem updateInterest_supported (s : DnaiState) (p : List Nat) (d : Nat)
    (h : d ∈ (updateInterest s p).ofInterest) : d ∈ s.supported := by
  simp only [updateInterest, List.mem_filter] at h
  simpa using h.2

/-- The SMF may at any time send N4 information to the I-SMF: ((sender, receiver, message), N4
information). -/
@[req "REQ-23502-4.23.9.0-003"]
def sendN4ToIsmf (send : Bool) (n4 : List Nat) : Option ((String × String × String) × List Nat) :=
  if send then some (("SMF", "I-SMF", "Nsmf_PDUSession_Update Request"), n4) else none

/-- The I-SMF may at any time forward to the SMF the N4 events of a local UPF:
((sender, receiver, message), events). -/
@[req "REQ-23502-4.23.9.0-004"]
def forwardN4Events (send : Bool) (events : List Nat) :
    Option ((String × String × String) × List Nat) :=
  if send && !events.isEmpty then
    some (("I-SMF", "SMF", "Nsmf_PDUSession_Update Request"), events)
  else none

/-- A local anchor controlled by an I-SMF, with the DNAI it serves and/or, with
multi-homing, its IPv6 prefix. -/
structure LocalPsa where
  psa : Nat
  dnai : Option Nat := none
  prefix_ : Option Nat := none
  deriving DecidableEq, Repr

/-- The user plane under the I-SMF. -/
structure Offload where
  iUpf : Nat
  branching : Option Nat := none
  psas : List LocalPsa := []
  deriving DecidableEq, Repr

/-- Whether a local PSA corresponds to a DNAI or, with multi-homing, to an IPv6
prefix. -/
def LocalPsa.identified (multiHoming : Bool) (p : LocalPsa) : Bool :=
  p.dnai.isSome || (multiHoming && p.prefix_.isSome)

/-- Several local PSAs may be inserted at one time behind a UL CL or Branching Point,
each corresponding to a DNAI and/or, with multi-homing, an IPv6 prefix. -/
@[req "REQ-23502-4.23.9.1-003"]
def addPsas (o : Offload) (ulcl : Nat) (multiHoming : Bool) (new : List LocalPsa) : Offload :=
  { iUpf := ulcl, branching := some ulcl,
    psas := o.psas ++ new.filter (·.identified multiHoming) }

/-- Added anchors keep the previous ones. -/
theorem addPsas_keeps (o : Offload) (u : Nat) (m : Bool) (n : List LocalPsa) (p : LocalPsa)
    (h : p ∈ o.psas) : p ∈ (addPsas o u m n).psas := by simp [addPsas, h]

/-- If needed, the CN Tunnel Info of the local N9 termination on PSA2 may be
determined. -/
@[req "REQ-23502-4.23.9.1-001"]
def psa2TunnelInfo (needed determine : Bool) (allocated : Nat) : Option Nat :=
  if needed && determine then some allocated else none

/-- The I-SMF may select a UPF acting as UL CL or Branching Point that replaces the
current I-UPF. -/
@[req "REQ-23502-4.23.9.1-002"]
def selectUlCl (selected : Option Nat) (o : Offload) : Offload :=
  match selected with
  | some upf => { o with iUpf := upf, branching := some upf }
  | none => o

/-- The SMF may also send a notification to the AF about the DNAIs of the PSAs added or removed:
((sender, receiver, service operation), DNAIs). -/
@[req "REQ-23502-4.23.9.1-004" "REQ-23502-4.23.9.2-003"]
def notifyAf (send : Bool) (changed : List LocalPsa) :
    Option ((String × String × String) × List Nat) :=
  if send then some (("SMF", "AF", "Nsmf_EventExposure_Notify"), changed.filterMap (·.dnai))
  else none

/-- The SMF may also send an "early" notification to the AF, before the change of the local PSAs:
((sender, receiver, service operation), (notification type, DNAIs)). -/
@[req "REQ-23502-4.23.9.3-004"]
def earlyNotifyAf (send : Bool) (changed : List LocalPsa) :
    Option ((String × String × String) × (String × List Nat)) :=
  if send then
    some (("SMF", "AF", "Nsmf_EventExposure_Notify"), ("EARLY", changed.filterMap (·.dnai)))
  else none

/-- The DNAIs of the new anchors may select the PCC rules applied at the UPFs of the
I-SMF. -/
@[req "REQ-23502-4.23.9.1-005"]
def rulesAtISmf (rules : List (Nat × Nat)) (psas : List LocalPsa) : List Nat :=
  (rules.filter fun r => psas.any (·.dnai == some r.2)).map (·.1)

/-- When traffic moves to or from PSA1, the SMF may update the rules of PSA1. -/
@[req "REQ-23502-4.23.9.1-006" "REQ-23502-4.23.9.2-004"]
def psa1Rules (trafficMoved update : Bool) (current new : List Nat) : List Nat :=
  if trafficMoved && update then new else current

/-- A changed CN Tunnel Info of PSA1 may be provided by the SMF. -/
@[req "REQ-23502-4.23.9.1-008"]
def psa1TunnelUpdate (old new : Nat) (provide : Bool) : Option Nat :=
  if old != new && provide then some new else none

/-- N4 information may leave the RAN tunnel information for the I-SMF to determine. -/
@[req "REQ-23502-4.23.9.1-007"]
def fillTunnel (ruleTunnel : Option Nat) (ranTunnelAtISmf : Nat) : Nat :=
  ruleTunnel.getD ranTunnelAtISmf

/-- The response of the I-SMF to the SMF may include the N4 information received from the local
UPFs: ((sender, receiver, message), N4 information). -/
@[req "REQ-23502-4.23.9.1-009" "REQ-23502-4.23.9.2-005" "REQ-23502-4.23.9.3-005"]
def ismfUpdateResponse (include_ : Bool) (fromLocalUpfs : List Nat) :
    (String × String × String) × List Nat :=
  (("I-SMF", "SMF", "Nsmf_PDUSession_Update Response"), if include_ then fromLocalUpfs else [])

/-- On removal of the local anchor the I-SMF may select a new I-UPF that replaces the UPF
acting as UL CL or Branching Point. -/
@[req "REQ-23502-4.23.9.2-001"]
def replaceUlCl (selected : Option Nat) (o : Offload) : Offload :=
  match selected with
  | some upf => { o with iUpf := upf, branching := none }
  | none => { o with branching := none }

/-- Several local PSAs may be removed; for each one the I-SMF gives the DNAI and, with
multi-homing, the IPv6 prefix. -/
@[req "REQ-23502-4.23.9.2-002"]
def removalReport (o : Offload) (gone : List Nat) : List (Option Nat × Option Nat) :=
  (o.psas.filter fun p => gone.contains p.psa).map fun p => (p.dnai, p.prefix_)

/-- The I-SMF tells the SMF that a change of traffic offload may occur:
((sender, receiver, message), indication). -/
@[req "REQ-23502-4.23.9.3-001"]
def offloadChangeNotice (mayChange : Bool) : Option ((String × String × String) × String) :=
  if mayChange then
    some (("I-SMF", "SMF", "Nsmf_PDUSession_Update Request"), "change of traffic offload")
  else none

/-- Several local PSAs may be changed. -/
@[req "REQ-23502-4.23.9.3-002"]
def changePsas (o : Offload) (gone : List Nat) (new : List LocalPsa) : Offload :=
  { o with psas := (o.psas.filter fun p => !gone.contains p.psa) ++ new }

/-- The SMF may issue a SM Policy Association Modification for the IP addresses allocated
or released: ((sender, receiver, procedure), (allocated, released)). -/
@[req "REQ-23502-4.23.9.3-003"]
def policyAssociationModification (issue : Bool) (allocated released : List Nat) :
    Option ((String × String × String) × (List Nat × List Nat)) :=
  if issue && !(allocated.isEmpty && released.isEmpty) then
    some (("SMF", "PCF", "SM Policy Association Modification"), (allocated, released))
  else none

/-- The simultaneous change may be triggered after an N2 or Xn handover. -/
@[req "REQ-23502-4.23.9.4-001" "REQ-23502-4.23.9.5-001"]
def mayTriggerAfterHandover (trigger afterN2 afterXn : Bool) : Bool :=
  trigger && (afterN2 || afterXn)

/-- On a move to non-3GPP access, an I-SMF inserted over 3GPP access may need to be
removed. -/
@[req "REQ-23502-4.23.15-001"]
def removeISmfOnMove (to3gpp insertedOver3gpp : Bool) : Bool := !to3gpp && insertedOver3gpp

/-- On handover to 3GPP access the UE performs a PDU Session Establishment with the ID of
the moved session, and an I-SMF and I-UPF may be selected:
(procedure, PDU Session ID, I-SMF and I-UPF). -/
@[req "REQ-23502-4.23.16.1-001"]
def handoverEstablishment (pduSessionId : Nat) (selected : Option (Nat × Nat)) :
    String × Nat × Option (Nat × Nat) :=
  ("PDU Session Establishment", pduSessionId, selected)

/-- A different V-SMF and a different V-UPF may be selected: (V-SMF, V-UPF). -/
@[req "REQ-23502-4.23.16.3.1-001"]
def selectVsmf (change : Bool) (current : Nat × Nat) (candidates : List (Nat × Nat)) :
    Nat × Nat :=
  if change then
    (candidates.find? fun c => c.1 != current.1 && c.2 != current.2).getD current
  else current

/-- QoS flows in the Create Response and in the N1 and N2 containers on the target
access. -/
structure TargetQos where
  response : List Nat
  inN1 : List Nat
  inN2 : List Nat
  deriving DecidableEq, Repr

/-- With an I-SMF selected, the SMF returns every QoS flow applicable on the target
access, so that the I-SMF can put all of them in the N1 and N2 containers. -/
@[req "REQ-23502-4.23.16.1-002"]
def targetQos (ismfSelected : Bool) (applicableOnTarget : Nat → Bool) (flows : List Nat) :
    Option TargetQos :=
  if ismfSelected then
    let all := flows.filter applicableOnTarget
    some ⟨all, all, all⟩
  else none

/-- With a new V-SMF, the H-SMF returns every applicable QoS flow and the V-SMF puts in
the N1 and N2 containers those acceptable to the VPLMN policies. -/
@[req "REQ-23502-4.23.16.3.1-002"]
def vplmnTargetQos (newVsmf : Bool) (applicableOnTarget acceptable : Nat → Bool)
    (flows : List Nat) : Option TargetQos :=
  if newVsmf then
    let all := flows.filter applicableOnTarget
    some ⟨all, all.filter acceptable, all.filter acceptable⟩
  else none

/-- The procedure is repeated for every PDU Session to be moved. -/
@[req "REQ-23502-4.23.16.2-001" "REQ-23502-4.23.16.3.1-003"]
def moveAll (sessions : List Nat) (move : Nat → Nat) : List Nat := sessions.map move

/-- Every session is moved. -/
theorem moveAll_length (s : List Nat) (f : Nat → Nat) : (moveAll s f).length = s.length := by
  simp [moveAll]

/-- With trusted non-3GPP access, TNAP and TNGF replace the untrusted access and
N3IWF, and clause 4.9.3 replaces 4.9.2. -/
@[req "REQ-23502-4.23.16.3.1-005" "REQ-23502-4.23.16.3.1-006" "REQ-23502-4.23.16.3.1-007"]
def trustedSubstitution (trusted : Bool) : String × String × String :=
  if trusted then ("TNAP", "TNGF", "4.9.3") else ("untrusted AN", "N3IWF", "4.9.2")

/-- The new or target V-SMF may apply VPLMN QoS policies. -/
@[req "REQ-23502-4.23.17-001" "REQ-23502-4.23.17-002" "REQ-23502-4.23.17-003"]
def vplmnQos (apply_ : Bool) (home visited : Nat) : Nat :=
  if apply_ then min home visited else home

end FiveGLean.TS23502.ISmf
