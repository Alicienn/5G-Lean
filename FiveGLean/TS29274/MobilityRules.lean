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
@[req "REQ-29274-7.3.1-006" "REQ-29274-7.3.1-007"]
def relocationRoutesOther : List Route :=
  [⟨.mme, .sgsn, .s3⟩, ⟨.mme, .amf, .n26⟩, ⟨.amf, .mme, .n26⟩, ⟨.amf, .mmeSrvcc, .n26⟩]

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
@[req "REQ-29274-7.3.1-011" "REQ-29274-7.3.1-013"]
def transferable (t : TargetSupport) : BearerKind → Bool
  | .ip => true
  | .nonIpSgi => t.nonIp
  | .ethernet => t.ethernet

/-- Relocation is not started when nothing can be transferred. -/
@[req "REQ-29274-7.3.1-012" "REQ-29274-7.3.1-014"]
def mayRelocate (t : TargetSupport) (bearers : List BearerKind) : Bool :=
  bearers.any (transferable t)

theorem mayRelocate_empty (t : TargetSupport) : mayRelocate t [] = false := rfl

/-- The response answers the request; the set up bearers tell the source which
bearers, SGi or SCEF, were accepted, and data forwarding uses them. -/
@[req "REQ-29274-7.3.2-002" "REQ-29274-7.3.2-003"]
def released (requested setUp : List Nat) : List Nat := requested.filter (!setUp.contains ·)

theorem released_all_setUp (r : List Nat) : released r r = [] := by
  simp [released, List.filter_eq_nil_iff]

/-- Completion is notified to the source and acknowledged. -/
@[req "REQ-29274-7.3.2-001" "REQ-29274-7.3.4-001" "REQ-29274-7.3.11-001" "REQ-29274-7.3.13-001"]
def acknowledges (notification : Nat) : Nat := notification + 1

/-! ## Context Request and Identification Request (clauses 7.3.5 to 7.3.9) -/

/-- Where a context or identification request is sent from and to. -/
@[req "REQ-29274-7.3.5-001" "REQ-29274-7.3.5-002" "REQ-29274-7.3.5-003"]
def contextRoutes : List Route :=
  [⟨.mme, .mme, .s10⟩, ⟨.mme, .sgsn, .s3⟩, ⟨.sgsn, .mme, .s3⟩, ⟨.sgsn, .sgsn, .s16⟩,
    ⟨.mme, .amf, .n26⟩, ⟨.amf, .mme, .n26⟩]

/-- How the identity of the UE is carried. -/
inductive Identity where
  | guti | ptmsi
  deriving DecidableEq, Repr

/-- An MME sends the GUTI and the request message for an MME, the RAI and P-TMSI
otherwise; an SGSN sends RAI and P-TMSI; an AMF the GUTI. -/
@[req "REQ-29274-7.3.5-005" "REQ-29274-7.3.5-006" "REQ-29274-7.3.5-007" "REQ-29274-7.3.5-011"]
def contextIdentity (sender : Node) (oldIsMme : Bool) : Identity :=
  match sender with
  | .mme => if oldIsMme then .guti else .ptmsi
  | .sgsn => .ptmsi
  | _ => .guti

/-- The old node maps between RAI/P-TMSI and GUTI, and an AMF to 5G-GUTI. -/
@[req "REQ-29274-7.3.5-008"]
def oldNodeIdentity (receiver : Node) (i : Identity) : Identity :=
  match receiver with
  | .mme => .guti
  | .amf => .guti
  | _ => i

/-- The same rules for Identification Request. -/
@[req "REQ-29274-7.3.8-004" "REQ-29274-7.3.8-005" "REQ-29274-7.3.8-006" "REQ-29274-7.3.8-008"]
def identificationIdentity : Node → Bool → Identity := contextIdentity

/-- Old node mapping for Identification Request, and the AMF's construction of
the GUTI from the 5G-GUTI. -/
@[req "REQ-29274-7.3.8-007"]
def identificationOldNode : Node → Identity → Identity := oldNodeIdentity

/-- The GUTI does not coexist with RAI, P-TMSI or P-TMSI signature; such a
message gets an error cause. -/
@[req "REQ-29274-7.3.8-011" "REQ-29274-7.3.8-012"]
def identityConflict (guti rai ptmsi signature : Bool) : Option Nat :=
  if guti && (rai || ptmsi || signature) then some CauseValue.mandatoryIeIncorrect else none

/-- Unused authentication vectors go to the new node only within the target
PLMN rules; an AMF sends none and discards those from an MME. -/
@[req "REQ-29274-7.3.5-012" "REQ-29274-7.3.5-013"
  "REQ-29274-7.3.8-013" "REQ-29274-8.38-046"]
def distributeVectors (sender receiver : Node) (samePlmn : Bool) (vectors : List Nat) : List Nat :=
  if sender == .amf || receiver == .amf then [] else if samePlmn then vectors else []

theorem distributeVectors_amf (r : Node) (s : Bool) (v : List Nat) :
    distributeVectors .amf r s v = [] := rfl

/-- The old node rejects with "Target access restricted for the subscriber"
when the subscription forbids the target RAT. The CIoT and Ethernet rejection
conditions of the clause are not modelled. -/
@[req "REQ-29274-7.3.6-002"]
def contextResponseCause (ratForbidden : Bool) : Nat :=
  if ratForbidden then CauseValue.targetAccessRestricted else CauseValue.requestAccepted

/-- Context Acknowledge answers only an accepting Context Response; otherwise
the old node goes on as if nothing was asked. -/
@[req "REQ-29274-7.3.7-001"]
def acknowledgeContext (cause : Nat) : Bool := cause == CauseValue.requestAccepted

/-- Identification Response goes back over S3, S10, S16 or N26; only the cause
is sent unless the request was accepted; a pool redirects by NRI. -/
@[req "REQ-29274-7.3.9-003"]
def identificationContent (cause : Nat) (elements : List Nat) : List Nat :=
  if cause = CauseValue.requestAccepted then elements else []

/-! ## Forward Access Context (clauses 7.3.10 and 7.3.11) -/

@[req "REQ-29274-7.3.10-006"]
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

/-- The cause: local for implicit detaches, complete for explicit ones, IMSI
only for the combined attached UE. -/
@[req "REQ-29274-7.3.12-005" "REQ-29274-7.3.12-008" "REQ-29274-7.3.12-009" "REQ-29274-7.3.12-016"]
def detachCause : DetachReason → DetachCause
  | .implicitDetach => .localDetach
  | .ueInitiated => .completeDetach
  | .explicitDetach => .completeDetach
  | .imsiOnlyDetach => .imsiOnly

@[req "REQ-29274-7.3.12-007"]
theorem detachCause_explicit :
    detachCause .ueInitiated = .completeDetach ∧ detachCause .explicitDetach = .completeDetach :=
  ⟨rfl, rfl⟩

/-- For SGs handling: combined PS/CS attached UEs get a Detach Type, and the
MME performs the matching IMSI detach. -/
@[req "REQ-29274-7.3.12-011" "REQ-29274-7.3.12-012" "REQ-29274-7.3.12-014"]
def sgsDetach : DetachCause → Bool × Bool
  | .psDetach => (true, false)
  | .combinedPsCs => (true, true)
  | .imsiOnly => (false, true)
  | _ => (false, false)

@[req "REQ-29274-7.3.12-013"]
theorem imsiOnly_keeps_eps : (sgsDetach .imsiOnly).1 = false := rfl

/-! ## Change Notification (clauses 7.3.14 and 7.3.15) -/

/-- The TEID is that of the peer, on S11/S4 and S5/S8; a receiver also accepts
zero from older implementations. -/
@[req "REQ-29274-7.3.14-003" "REQ-29274-7.3.15-005"]
def acceptsTeid (expected received : Nat) : Bool := received == expected || received == 0

theorem acceptsTeid_zero (e : Nat) : acceptsTeid e 0 = true := by simp [acceptsTeid]

/-! ## Other messages (clauses 7.3.16 to 7.3.22) -/

/-- Relocation Cancel Request paths, from the source to the target node. -/
@[req "REQ-29274-7.3.16-001"]
def relocationCancelRoutes : List Route :=
  [⟨.mme, .mme, .s10⟩, ⟨.mme, .sgsn, .s3⟩, ⟨.sgsn, .mme, .s3⟩, ⟨.sgsn, .sgsn, .s16⟩,
    ⟨.mme, .amf, .n26⟩, ⟨.amf, .mme, .n26⟩, ⟨.amf, .mmeSrvcc, .n26⟩]

/-- RAN Information Relay paths. -/
@[req "REQ-29274-7.3.19-001" "REQ-29274-7.3.19-002"]
def ranInformationRoutes : List Route :=
  [⟨.sgsn, .mme, .s3⟩, ⟨.mme, .sgsn, .s3⟩, ⟨.sgsn, .sgsn, .s16⟩]

/-- Configuration Transfer Tunnel carries eNodeB and RAN configuration over S10
and N26. -/
@[req "REQ-29274-7.3.18-002" "REQ-29274-7.3.18-004"]
def configurationRoutes : List Route :=
  [⟨.mme, .mme, .s10⟩, ⟨.mme, .amf, .n26⟩, ⟨.amf, .mme, .n26⟩]

/-- ISR Status Indication: sent to the ISR associated node for restoration after
an SGW failure and for HSS based P-CSCF restoration. -/
@[req "REQ-29274-7.3.20-001" "REQ-29274-7.3.20-002" "REQ-29274-7.3.20-003"]
def isrStatusNeeded (isrActive sgwFailure pcscfRestoration : Bool) : Bool :=
  isrActive && (sgwFailure || pcscfRestoration)

/-! ## Suspend, resume, paging, alert and activity (clause 7.4) -/

/-- Suspend Notification and Acknowledge paths. -/
@[req "REQ-29274-7.4.1-003" "REQ-29274-7.4.1-004" "REQ-29274-7.4.1-005"
  "REQ-29274-7.4.2-003"]
def suspendRoutes : List Route :=
  [⟨.sgsn, .sgsn, .s16⟩, ⟨.sgsn, .sgw, .s4⟩, ⟨.sgw, .pgw, .s5⟩, ⟨.sgw, .pgw, .s8⟩]

@[req "REQ-29274-7.4.2-004" "REQ-29274-7.4.2-005"]
def suspendAckRoutes : List Route := suspendRoutes.map (fun r => ⟨r.receiver, r.sender, r.iface⟩)

/-- A suspended UE's packets should be discarded by the PGW, and forwarded after
resumption, over S4-U for S4-U bearers. -/
@[req "REQ-29274-7.4.1-006" "REQ-29274-7.4.3-004"]
def forwardPackets (suspended : Bool) : Bool := !suspended

/-- An old Suspend Notification without IMSI received on S11 is rejected. -/
@[req "REQ-29274-7.4.2-006"]
def suspendWithoutImsi (iface : Interface) (imsi : Option Nat) : Option Nat :=
  if iface == .s11 && imsi.isNone then some CauseValue.mandatoryIeMissing else none

/-- Alert MME and UE Activity Notifications are acknowledged. -/
@[req "REQ-29274-7.4.9-001" "REQ-29274-7.4.7-001"]
def activityAcknowledge (notification : Nat) : Nat := notification + 1

/-! ## Forwarding tunnels, piggybacking, trace and partial failure -/

/-- Create Forwarding Tunnel goes from the MME to the SGW; a failure response
has only the cause. -/
@[req "REQ-29274-7.5.2-002"]
def forwardingResponse (accepted : Bool) (elements : List Nat) : List Nat :=
  if accepted then elements else []

/-- Trace activation and deactivation follow S11/S4, S2a/S2b and S5/S8. -/
@[req "REQ-29274-7.12.1-001" "REQ-29274-7.12.2-001"]
def traceRoutes : List Route :=
  [⟨.mme, .sgw, .s11⟩, ⟨.sgsn, .sgw, .s4⟩, ⟨.twan, .pgw, .s2a⟩, ⟨.epdg, .pgw, .s2b⟩,
    ⟨.sgw, .pgw, .s5⟩, ⟨.sgw, .pgw, .s8⟩]

/-- Delete PDN Connection Set uses TEID 0 and only one type of FQ-CSID; a
combined node sends one request per role. -/
@[req "REQ-29274-7.9.1-013"]
def csidSetOk (kinds : List Nat) : Bool := kinds.all (· == kinds.headD 0)

@[req "REQ-29274-7.9.1-001" "REQ-29274-7.9.1-011" "REQ-29274-7.9.2-002"]
def partialFailureInterfaces : List Interface := [.s2a, .s2b, .s5, .s8, .s11]

/-- TEID 0 in the response too; accepted even when nothing matches, rejected
when the receiver cannot store a CSID; the SGW answers independently. -/
@[req "REQ-29274-7.9.2-004" "REQ-29274-7.9.2-005"]
def deleteSetCause (canStore : Bool) : Nat :=
  if canStore then CauseValue.requestAccepted else CauseValue.requestRejected

/-- PGW restart and downlink triggering messages of the restoration
procedures. -/
@[req "REQ-29274-7.9.5-002" "REQ-29274-8.83-002"]
def restartNotification (prnBoth restarted failed : Bool) : Bool × Bool :=
  (prnBoth && restarted, prnBoth && failed)

/-- A node sends the Features element when it supports a feature on this
interface, or supports any feature and does not know the peer's interface type. -/
@[req "REQ-29274-7.1.1-001" "REQ-29274-7.1.2-001"]
def mustSendFeatures (onThisInterface anyFeature interfaceKnown : Bool) : Bool :=
  onThisInterface || (anyFeature && !interfaceKnown)

end FiveGLean.TS29274.MobilityRules
