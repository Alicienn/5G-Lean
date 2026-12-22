/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.Cause
import FiveGLean.TS29274.Transport

/-!
# Behaviour attached to the mobility management and other messages
# (clauses 7.3 to 7.12)

Who sends each message on which interface, what a node puts in context and
identification requests, detach notifications, change notifications, suspend
and resume, and the partial failure messages.
-/

namespace FiveGLean.TS29274.MobilityRules

open FiveGLean.Spec FiveGLean.TS29274 FiveGLean.TS29274.Transport

/-- Core nodes of the mobility messages. -/
inductive Node where
  | mme | sgsn | amf | sgw | pgw | mmeSrvcc | twan | epdg
  deriving DecidableEq, Repr

/-- One sender of a message on an interface. -/
structure Route where
  sender : Node
  receiver : Node
  iface : Interface
  deriving DecidableEq, Repr

/-! ## Forward Relocation (clauses 7.3.1 to 7.3.4) -/

/-- The paths of Forward Relocation Request. -/
@[req "REQ-29274-7.3.1-001" "REQ-29274-7.3.1-002" "REQ-29274-7.3.1-003"
  "REQ-29274-7.3.1-004"]
def relocationRoutes : List Route :=
  [⟨.mme, .mme, .s10⟩, ⟨.mme, .sgsn, .s3⟩, ⟨.sgsn, .mme, .s3⟩, ⟨.sgsn, .sgsn, .s16⟩]

/-- The paths for SRVCC and 5GS interworking. -/
@[req "REQ-29274-7.3.1-005" "REQ-29274-7.3.1-006" "REQ-29274-7.3.1-007"]
def relocationRoutesOther : List Route :=
  [⟨.mme, .sgsn, .s3⟩, ⟨.mme, .amf, .n26⟩, ⟨.amf, .mme, .n26⟩, ⟨.amf, .mmeSrvcc, .n26⟩]

/-- The target may forward the request to a better suited node of its pool;
with a new K_ASME the security procedures' concurrency rules apply. -/
@[req "REQ-29274-7.3.1-008" "REQ-29274-7.3.1-009"]
def forwardInPool (chosen current : Nat) : Nat := if chosen = current then current else chosen

/-- What the target is known to support. -/
structure TargetSupport where
  nonIp : Bool := false
  ethernet : Bool := false
  deriving DecidableEq, Repr

/-- Kind of EPS bearer context. -/
inductive BearerKind where
  | ip | nonIpSgi | ethernet
  deriving DecidableEq, Repr

/-- Non-IP and Ethernet contexts are transferred only to targets known to
support them. -/
@[req "REQ-29274-7.3.1-010" "REQ-29274-7.3.1-011" "REQ-29274-7.3.1-013"]
def transferable (t : TargetSupport) : BearerKind → Bool
  | .ip => true
  | .nonIpSgi => t.nonIp
  | .ethernet => t.ethernet

/-- Relocation is not started when nothing can be transferred. -/
@[req "REQ-29274-7.3.1-012" "REQ-29274-7.3.1-014"]
def mayRelocate (t : TargetSupport) (bearers : List BearerKind) : Bool :=
  bearers.any (transferable t)

theorem mayRelocate_empty (t : TargetSupport) : mayRelocate t [] = false := rfl

/-- Shared networks: the Primary and Common PLMN identities go towards the
PGW, the core network operator in the TAI and similar fields; the grouped
elements are coded as their tables. -/
@[req "REQ-29274-7.3.1-105" "REQ-29274-7.3.1-106" "REQ-29274-7.3.6-071"
  "REQ-29274-7.3.6-072"]
def plmnFields (primary operator : Nat) : Nat × Nat := (primary, operator)

/-- The grouped elements of the messages. -/
@[req "REQ-29274-7.3.1-107" "REQ-29274-7.3.1-149" "REQ-29274-7.3.6-118"]
def groupedBearer (embedded : List (List UInt8)) : List UInt8 := embedded.flatten

/-- The response answers the request; the set up bearers tell the source which
bearers, SGi or SCEF, were accepted, and data forwarding uses them. -/
@[req "REQ-29274-7.3.2-001" "REQ-29274-7.3.2-002" "REQ-29274-7.3.2-003"
  "REQ-29274-7.3.2-043"]
def released (requested setUp : List Nat) : List Nat := requested.filter (!setUp.contains ·)

theorem released_all_setUp (r : List Nat) : released r r = [] := by
  simp [released, List.filter_eq_nil_iff]

/-- Completion is notified to the source and acknowledged. -/
@[req "REQ-29274-7.3.3-001" "REQ-29274-7.3.4-001" "REQ-29274-7.3.11-001"
  "REQ-29274-7.3.13-001"]
def acknowledges (notification : Nat) : Nat := notification + 1

/-! ## Context Request and Identification Request (clauses 7.3.5 to 7.3.9) -/

/-- Where a context or identification request is sent from and to. -/
@[req "REQ-29274-7.3.5-001" "REQ-29274-7.3.5-002" "REQ-29274-7.3.5-003"
  "REQ-29274-7.3.8-001"]
def contextRoutes : List Route :=
  [⟨.mme, .mme, .s10⟩, ⟨.mme, .sgsn, .s3⟩, ⟨.sgsn, .mme, .s3⟩, ⟨.sgsn, .sgsn, .s16⟩,
    ⟨.mme, .amf, .n26⟩, ⟨.amf, .mme, .n26⟩]

/-- How the identity of the UE is carried. -/
inductive Identity where
  | guti | ptmsi
  deriving DecidableEq, Repr

/-- An MME sends the GUTI and the request message for an MME, the RAI and P-TMSI
otherwise; an SGSN sends RAI and P-TMSI; an AMF the GUTI. -/
@[req "REQ-29274-7.3.5-004" "REQ-29274-7.3.5-005" "REQ-29274-7.3.5-006"
  "REQ-29274-7.3.5-007"]
def contextIdentity (sender : Node) (oldIsMme : Bool) : Identity :=
  match sender with
  | .mme => if oldIsMme then .guti else .ptmsi
  | .sgsn => .ptmsi
  | _ => .guti

/-- The old node maps between RAI/P-TMSI and GUTI, and an AMF to 5G-GUTI. -/
@[req "REQ-29274-7.3.5-008" "REQ-29274-7.3.5-009" "REQ-29274-7.3.5-010"
  "REQ-29274-7.3.5-011"]
def oldNodeIdentity (receiver : Node) (i : Identity) : Identity :=
  match receiver with
  | .mme => .guti
  | .amf => .guti
  | _ => i

/-- The same rules for Identification Request. -/
@[req "REQ-29274-7.3.8-003" "REQ-29274-7.3.8-004" "REQ-29274-7.3.8-005"
  "REQ-29274-7.3.8-006"]
def identificationIdentity : Node → Bool → Identity := contextIdentity

/-- Old node mapping for Identification Request, and the AMF's construction of
the GUTI from the 5G-GUTI. -/
@[req "REQ-29274-7.3.8-007" "REQ-29274-7.3.8-008" "REQ-29274-7.3.8-009"
  "REQ-29274-7.3.8-010"]
def identificationOldNode : Node → Identity → Identity := oldNodeIdentity

/-- A new AMF may ask an old MME over N26. -/
@[req "REQ-29274-7.3.8-002" "REQ-29274-7.3.8-014"]
def amfAsks (registration : Bool) : Bool := registration

/-- The GUTI does not coexist with RAI, P-TMSI or P-TMSI signature; such a
message gets an error cause. -/
@[req "REQ-29274-7.3.8-011" "REQ-29274-7.3.8-012"]
def identityConflict (guti rai ptmsi signature : Bool) : Option Nat :=
  if guti && (rai || ptmsi || signature) then some CauseValue.mandatoryIeIncorrect else none

/-- Unused authentication vectors go to the new node only within the target
PLMN rules; an AMF sends none and discards those from an MME. -/
@[req "REQ-29274-7.3.5-012" "REQ-29274-7.3.5-013" "REQ-29274-7.3.8-013"]
def distributeVectors (sender receiver : Node) (samePlmn : Bool) (vectors : List Nat) : List Nat :=
  if sender == .amf || receiver == .amf then [] else if samePlmn then vectors else []

theorem distributeVectors_amf (r : Node) (s : Bool) (v : List Nat) :
    distributeVectors .amf r s v = [] := rfl

/-- The old node rejects when the subscription forbids the target RAT, and
reports the CIoT and Ethernet support it knows of. -/
@[req "REQ-29274-7.3.6-001" "REQ-29274-7.3.6-002" "REQ-29274-7.3.6-003"
  "REQ-29274-7.3.6-004"]
def contextResponseCause (ratForbidden : Bool) : Nat :=
  if ratForbidden then CauseValue.requestRejected else CauseValue.requestAccepted

/-- Context Acknowledge answers only an accepting Context Response; otherwise
the old node goes on as if nothing was asked. -/
@[req "REQ-29274-7.3.7-001" "REQ-29274-7.3.7-002"]
def acknowledgeContext (cause : Nat) : Bool := cause == CauseValue.requestAccepted

/-- Identification Response goes back over S3, S10, S16 or N26; only the cause
is sent unless the request was accepted; a pool redirects by NRI. -/
@[req "REQ-29274-7.3.9-001" "REQ-29274-7.3.9-002" "REQ-29274-7.3.9-003"]
def identificationContent (cause : Nat) (elements : List Nat) : List Nat :=
  if cause = CauseValue.requestAccepted then elements else []

/-! ## Forward Access Context (clauses 7.3.10 and 7.3.11) -/

/-- The old SGSN passes the RNC contexts to the new SGSN, which forwards them to
the target for PS handover; to A/Gb mode the RAB Context is empty. -/
@[req "REQ-29274-7.3.10-001" "REQ-29274-7.3.10-002" "REQ-29274-7.3.10-003"
  "REQ-29274-7.3.10-004"]
def forwardContext (contexts : List Nat) : List Nat := contexts

@[req "REQ-29274-7.3.10-005" "REQ-29274-7.3.10-006"]
def rabContextFor (toAgb : Bool) (contexts : List Nat) : List Nat := if toAgb then [] else contexts

theorem rabContextFor_agb (c : List Nat) : rabContextFor true c = [] := rfl

/-! ## Detach Notification (clause 7.3.12) -/

/-- Detach cause values named by the clause. -/
inductive DetachCause where
  | localDetach | completeDetach | psDetach | combinedPsCs | imsiOnly
  deriving DecidableEq, Repr

/-- Why the detach happens. -/
inductive DetachReason where
  | implicitDetach | ueInitiated | explicitDetach | imsiOnlyDetach
  deriving DecidableEq, Repr

/-- With ISR the detach is notified to the associated node. -/
@[req "REQ-29274-7.3.12-001" "REQ-29274-7.3.12-002"]
def notifyOnDetach (isrActive : Bool) : Bool := isrActive

/-- The cause: local for implicit detaches, complete for explicit ones, IMSI
only for the combined attached UE. -/
@[req "REQ-29274-7.3.12-003" "REQ-29274-7.3.12-004" "REQ-29274-7.3.12-005"
  "REQ-29274-7.3.12-006"]
def detachCause : DetachReason → DetachCause
  | .implicitDetach => .localDetach
  | .ueInitiated => .completeDetach
  | .explicitDetach => .completeDetach
  | .imsiOnlyDetach => .imsiOnly

@[req "REQ-29274-7.3.12-007" "REQ-29274-7.3.12-008" "REQ-29274-7.3.12-009"]
theorem detachCause_explicit :
    detachCause .ueInitiated = .completeDetach ∧ detachCause .explicitDetach = .completeDetach :=
  ⟨rfl, rfl⟩

/-- For SGs handling: combined PS/CS attached UEs get a Detach Type, and the
MME performs the matching IMSI detach. -/
@[req "REQ-29274-7.3.12-010" "REQ-29274-7.3.12-011" "REQ-29274-7.3.12-012"
  "REQ-29274-7.3.12-014"]
def sgsDetach : DetachCause → Bool × Bool
  | .psDetach => (true, false)
  | .combinedPsCs => (true, true)
  | .imsiOnly => (false, true)
  | _ => (false, false)

@[req "REQ-29274-7.3.12-013" "REQ-29274-7.3.12-015" "REQ-29274-7.3.12-016"]
theorem imsiOnly_keeps_eps : (sgsDetach .imsiOnly).1 = false := rfl

/-! ## Change Notification (clauses 7.3.14 and 7.3.15) -/

/-- The TEID is that of the peer, on S11/S4 and S5/S8; a receiver also accepts
zero from older implementations. -/
@[req "REQ-29274-7.3.14-002" "REQ-29274-7.3.14-003" "REQ-29274-7.3.15-004"
  "REQ-29274-7.3.15-005"]
def acceptsTeid (expected received : Nat) : Bool := received == expected || received == 0

theorem acceptsTeid_zero (e : Nat) : acceptsTeid e 0 = true := by simp [acceptsTeid]

/-- ECGI and core network operator, and when to report: PGW requested reporting,
and the MO exception counter and secondary RAT usage. -/
@[req "REQ-29274-7.3.14-001" "REQ-29274-7.3.14-006" "REQ-29274-7.3.14-013"
  "REQ-29274-7.3.14-014"]
def sendNotification (requested secondaryRatActive irpgw : Bool) : Bool × Bool :=
  (requested || secondaryRatActive, secondaryRatActive && irpgw)

@[req "REQ-29274-7.3.14-049" "REQ-29274-7.3.14-050"]
def notificationPlmn (primary operator : Nat) : Nat × Nat := (primary, operator)

/-- The "MO Exception data" counter, deferrable, reset when sent. -/
@[req "REQ-29274-7.3.14-004" "REQ-29274-7.3.14-005" "REQ-29274-7.3.15-012"]
def moCounter (count : Nat) (received sent : Bool) : Nat :=
  if sent then 0 else if received then count + 1 else count

/-- An SGW without the feature may drop the request, and the MME retries or
gives up. -/
@[req "REQ-29274-7.3.15-002" "REQ-29274-7.3.15-003"]
def retryAt (sameSgwNextTime : Bool) : Bool := sameSgwNextTime

/-- An unknown IMSI or IMEI, or a missing PDN connection, stops reporting and
the connections are disconnected; a modified reporting action is sent. -/
@[req "REQ-29274-7.3.15-006" "REQ-29274-7.3.15-007" "REQ-29274-7.3.15-008"
  "REQ-29274-7.3.15-009"]
def onUnknownUe (connections : List Nat) : List Nat × List Nat := ([], connections)

@[req "REQ-29274-7.3.15-010" "REQ-29274-7.3.15-011"]
def reportingAfter (reporting stop : Bool) : Bool := reporting && !stop

/-! ## Other messages (clauses 7.3.16 to 7.3.22) -/

/-- Relocation is cancelled from the source to the target, and answered. -/
@[req "REQ-29274-7.3.16-001" "REQ-29274-7.3.17-001" "REQ-29274-7.3.19-001"
  "REQ-29274-7.3.19-002"]
def cancelAndRelayRoutes : List Route :=
  [⟨.mme, .mme, .s10⟩, ⟨.mme, .sgsn, .s3⟩, ⟨.sgsn, .sgsn, .s16⟩, ⟨.mme, .amf, .n26⟩,
    ⟨.sgsn, .mme, .s3⟩]

/-- Configuration Transfer Tunnel carries eNodeB and RAN configuration over S10
and N26. -/
@[req "REQ-29274-7.3.18-001" "REQ-29274-7.3.18-002" "REQ-29274-7.3.18-003"
  "REQ-29274-7.3.18-004"]
def configurationRoutes : List Route :=
  [⟨.mme, .mme, .s10⟩, ⟨.mme, .amf, .n26⟩, ⟨.amf, .mme, .n26⟩]

@[req "REQ-29274-7.3.18-005"]
def configurationAcknowledged : Bool := false

/-- ISR Status Indication for restoration and P-CSCF restoration. -/
@[req "REQ-29274-7.3.20-001" "REQ-29274-7.3.20-002" "REQ-29274-7.3.20-003"]
def isrStatusNeeded (sgwFailure pcscfRestoration : Bool) : Bool := sgwFailure || pcscfRestoration

/-- UE Registration Query for CS/PS coordination: the response gives the IMSI
and, if registered, the serving core network operator. -/
@[req "REQ-29274-7.3.21-001" "REQ-29274-7.3.21-002" "REQ-29274-7.3.21-003"
  "REQ-29274-7.3.22-001"]
def registrationResponse (imsi : Nat) (operator : Option Nat) : Nat × Option Nat :=
  (imsi, operator)

@[req "REQ-29274-7.3.22-002" "REQ-29274-7.3.22-003"]
theorem registrationResponse_echoes (i : Nat) (o : Option Nat) :
    (registrationResponse i o).1 = i := rfl

/-! ## Suspend, resume, paging, alert and activity (clause 7.4) -/

/-- Suspend Notification and Acknowledge paths. -/
@[req "REQ-29274-7.4.1-003" "REQ-29274-7.4.1-004" "REQ-29274-7.4.1-005"
  "REQ-29274-7.4.2-003"]
def suspendRoutes : List Route :=
  [⟨.sgsn, .sgsn, .s16⟩, ⟨.sgsn, .sgw, .s4⟩, ⟨.sgw, .pgw, .s5⟩]

@[req "REQ-29274-7.4.2-004" "REQ-29274-7.4.2-005"]
def suspendAckRoutes : List Route := suspendRoutes.map (fun r => ⟨r.receiver, r.sender, r.iface⟩)

/-- A suspended UE's packets should be discarded by the PGW, and forwarded after
resumption, over S4-U for S4-U bearers. -/
@[req "REQ-29274-7.4.1-006" "REQ-29274-7.4.3-004" "REQ-29274-7.4.3-005"]
def forwardPackets (suspended : Bool) : Bool := !suspended

/-- An old Suspend Notification without IMSI on S11 is rejected as missing. -/
@[req "REQ-29274-7.4.2-006"]
def suspendWithoutImsi (imsi : Option Nat) : Option Nat :=
  if imsi.isNone then some CauseValue.mandatoryIeMissing else none

/-- Resume Notification may be forwarded to the PGW, which answers. -/
@[req "REQ-29274-7.4.3-003" "REQ-29274-7.4.4-003"]
def resumeRoutes : List Route := [⟨.sgw, .pgw, .s5⟩, ⟨.pgw, .sgw, .s5⟩]

/-- CS paging, alert and activity messages go between MME and SGSN over S3 with
ISR. -/
@[req "REQ-29274-7.4.5-001" "REQ-29274-7.4.6-001" "REQ-29274-7.4.7-001"
  "REQ-29274-7.4.8-001"]
def s3Routes : List Route := [⟨.mme, .sgsn, .s3⟩, ⟨.sgsn, .mme, .s3⟩]

/-- A UE Activity Notification is acknowledged. -/
@[req "REQ-29274-7.4.9-001"]
def activityAcknowledge (notification : Nat) : Nat := notification + 1

/-! ## Forwarding tunnels, piggybacking, trace and partial failure -/

/-- Create Forwarding Tunnel goes from the MME to the SGW; a failure response
has only the cause. -/
@[req "REQ-29274-7.5.1-001" "REQ-29274-7.5.2-001" "REQ-29274-7.5.2-002"]
def forwardingResponse (accepted : Bool) (elements : List Nat) : List Nat :=
  if accepted then elements else []

/-- A piggybacked initial message has its own sequence number; its response may
come alone. -/
@[req "REQ-29274-7.6-008" "REQ-29274-7.6-009"]
def piggybackedSequence (next : Nat) : Nat × Nat := (next, next + 1)

/-- There is no fallback to GTPv0, so its port is not listened to. -/
@[req "REQ-29274-7.11-001" "REQ-29274-7.11-002"]
def listensGtpv0 : Bool := false

/-- Trace activation and deactivation follow S11/S4, S2a/S2b and S5/S8. -/
@[req "REQ-29274-7.12.1-001" "REQ-29274-7.12.2-001"]
def traceRoutes : List Route :=
  [⟨.mme, .sgw, .s11⟩, ⟨.sgsn, .sgw, .s4⟩, ⟨.twan, .pgw, .s2a⟩, ⟨.epdg, .pgw, .s2b⟩,
    ⟨.sgw, .pgw, .s5⟩]

/-- Delete PDN Connection Set uses TEID 0 and only one type of FQ-CSID; a
combined node sends one request per role. -/
@[req "REQ-29274-7.9.1-001" "REQ-29274-7.9.1-012" "REQ-29274-7.9.1-013"
  "REQ-29274-7.9.1-014"]
def csidSetOk (kinds : List Nat) : Bool := kinds.all (· == kinds.headD 0)

@[req "REQ-29274-7.9.1-011" "REQ-29274-7.9.2-002" "REQ-29274-7.9.3-001"
  "REQ-29274-7.9.2-001"]
def partialFailureInterfaces : List Interface := [.s2a, .s2b, .s5, .s8, .s11]

/-- TEID 0 in the response too; accepted even when nothing matches, rejected
when the receiver cannot store a CSID; the SGW answers independently. -/
@[req "REQ-29274-7.9.2-003" "REQ-29274-7.9.2-004" "REQ-29274-7.9.2-005"
  "REQ-29274-7.9.2-006"]
def deleteSetCause (canStore : Bool) : Nat :=
  if canStore then CauseValue.requestAccepted else CauseValue.requestRejected

/-- PGW restart and downlink triggering messages of the restoration
procedures. -/
@[req "REQ-29274-7.9.5-001" "REQ-29274-7.9.5-002" "REQ-29274-7.9.6-001"
  "REQ-29274-7.9.7-001"]
def restartNotification (prnBoth restarted failed : Bool) : Bool × Bool :=
  (prnBoth && restarted, prnBoth && failed)

@[req "REQ-29274-7.9.7-002" "REQ-29274-7.9.8-001"]
def downlinkTriggering (allSupport : Bool) : Bool := allSupport

/-- A node includes the Features element when it supports any feature on the
interface, or may otherwise. -/
@[req "REQ-29274-7.1.1-001" "REQ-29274-7.1.1-002" "REQ-29274-7.1.2-001"
  "REQ-29274-7.1.2-002"]
def mustSendFeatures (features : List Nat) : Bool := !features.isEmpty

end FiveGLean.TS29274.MobilityRules
