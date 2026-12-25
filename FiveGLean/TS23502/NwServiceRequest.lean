/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.RmCm
import FiveGLean.TS23501.Session

/-!
# TS 23.502 clause 4.2.3.3: Network Triggered Service Request

Computable model of the network triggered Service Request procedure (packet J8-p):

* the UPF side: data notification on the first downlink packet of a QoS flow;
* the AMF decision on a `Namf_Communication_N1N2MessageTransfer` request
  (`amfHandleN1N2`): deliver, page over 3GPP access, notify through the other access, or
  answer with one of the stated causes;
* the SMF reaction to the AMF answer (guard timer, UPF instructions, extended buffering);
* the content of the N2 Paging message and the paging strategies;
* the UE reaction to a paging request or a NAS Notification;
* the follow-up actions (URLLC session activation, new 5G-GUTI).

Waivers: `FiveGLean/TS23502/WaiversNwServiceRequest.md`.
-/

namespace FiveGLean.TS23502

open FiveGLean.Spec FiveGLean.TS23501

/-! ## UPF: data notification -/

/-- What the UPF does with downlink data when no AN tunnel information is stored. -/
inductive DlHandling where
  | buffer
  | forwardToSmf
  deriving DecidableEq, Repr

/-- UPF downlink state of one PDU session. -/
structure UpfDlState where
  anTunnel : Option Nat := none
  handling : DlHandling := .buffer
  /-- The SMF asked the UPF not to send Data Notifications. -/
  suppressNotification : Bool := false
  /-- QoS flows for which a Data Notification has already been sent. -/
  notifiedFlows : List Nat := []
  deriving DecidableEq, Repr

/-- A Data Notification sent from the UPF to the SMF. -/
structure DataNotification where
  flow : Nat
  /-- DSCP / TOS / TC value, present only with Paging Policy Differentiation. -/
  dscp : Option Nat
  deriving DecidableEq, Repr

/-- Without AN tunnel information the UPF buffers or forwards to the SMF, as instructed. -/
@[req "REQ-23502-4.2.3.3-005"]
def upfDlDisposition (s : UpfDlState) : Option DlHandling :=
  if s.anTunnel.isNone then some s.handling else none

/-- Downlink packet of a QoS flow arriving at the UPF: the new state and the Data
Notification, if any. -/
@[req "REQ-23502-4.2.3.3-006" "REQ-23502-4.2.3.3-007" "REQ-23502-4.2.3.3-008"]
def upfDownlink (s : UpfDlState) (flow dscp : Nat) (pdu : PduType) (ppd : Bool) :
    UpfDlState × Option DataNotification :=
  if s.anTunnel.isSome || s.suppressNotification || s.notifiedFlows.contains flow then (s, none)
  else
    ({ s with notifiedFlows := flow :: s.notifiedFlows },
     some ⟨flow, if ppd && pdu.isIp then some dscp else none⟩)

/-- The first packet of a flow, without tunnel and suppression, triggers a notification. -/
@[req "REQ-23502-4.2.3.3-006"]
theorem upf_first_packet_notifies (s : UpfDlState) (flow dscp : Nat) (pdu : PduType)
    (ppd : Bool) (ht : s.anTunnel = none) (hs : s.suppressNotification = false)
    (hf : flow ∉ s.notifiedFlows) :
    (upfDownlink s flow dscp pdu ppd).2 ≠ none := by
  simp [upfDownlink, ht, hs, hf]

/-- Another QoS flow of the same session triggers another notification. -/
@[req "REQ-23502-4.2.3.3-007"]
theorem upf_other_flow_notifies (s : UpfDlState) (flow flow' dscp dscp' : Nat) (pdu : PduType)
    (ppd : Bool) (ht : s.anTunnel = none) (hs : s.suppressNotification = false)
    (hf : flow ∉ s.notifiedFlows) (hf' : flow' ∉ s.notifiedFlows) (hne : flow' ≠ flow) :
    ((upfDownlink (upfDownlink s flow dscp pdu ppd).1 flow' dscp' pdu ppd).2) ≠ none := by
  simp [upfDownlink, ht, hs, hf, hf', hne]

/-- The DSCP is included exactly for IP sessions with Paging Policy Differentiation. -/
theorem upf_dscp_only_for_ip (s : UpfDlState) (flow dscp : Nat) (pdu : PduType) (ppd : Bool)
    (n : DataNotification) (h : (upfDownlink s flow dscp pdu ppd).2 = some n) :
    n.dscp.isSome = (ppd && pdu.isIp) := by
  unfold upfDownlink at h
  split at h
  · simp at h
  · simp at h
    subst h
    cases ppd <;> cases pdu.isIp <;> simp

/-! ## AMF: decision on a N1N2 message transfer -/

/-- AMF-side view of the UE needed to handle a `Namf_Communication_N1N2MessageTransfer`. -/
structure AmfUeContext where
  rm : DualRmState
  cm : DualCmState
  /-- The UE is registered over both accesses in the same PLMN. -/
  samePlmn : Bool := true
  /-- The UE uses MICO mode. -/
  mico : Bool := false
  /-- The AMF is able to page the UE. -/
  reachable : Bool := true
  /-- The AMF stores the request and answers asynchronously when the UE is unreachable. -/
  asyncComm : Bool := false
  /-- The context holds Paging Restriction Information and local policy blocks the paging. -/
  pagingBlocked : Bool := false
  /-- The SMF subscribed to the UE reachability event. -/
  smfSubscribedReachability : Bool := true
  /-- A Registration procedure with AMF change is in progress. -/
  regWithAmfChange : Bool := false
  /-- Local policy: notify through the other access when it is CM-CONNECTED. -/
  preferNotifyViaOther : Bool := false
  /-- The network and the UE support Paging Cause Indication for Voice Service. -/
  voiceFeature : Bool := false
  /-- The AMF detects that the UE is in a Non-Allowed Area. -/
  nonAllowedArea : Bool := false
  deriving DecidableEq, Repr

/-- Content of the N1N2 request that the AMF needs. -/
structure N1N2Request where
  /-- Access to which the PDU session of the request is associated. -/
  pduAccess : Access
  /-- The ARP is associated with priority services (MPS, MCS). -/
  priorityArp : Bool := false
  /-- The downlink data is related to voice service. -/
  voiceRelated : Bool := false
  /-- The request is for a regulatory prioritized service. -/
  regulatoryPriority : Bool := false
  deriving DecidableEq, Repr

/-- Answers of the AMF to the NF that invoked the N1N2 message transfer. -/
inductive N1N2Response where
  | transferred
  | attemptingToReach
  /-- The UE is unreachable; the flag is the indication that the SMF need not re-trigger. -/
  | ueNotReachable (smfNeedNotRetrigger : Bool)
  | reachableOnlyRegulatory
  | asyncInvoked
  | pagingBlocked
  | temporarilyRejected
  deriving DecidableEq, Repr

/-- What the AMF does towards the UE. -/
inductive AmfAction where
  | none
  | deliver
  | page (a : Access)
  | nasNotify (via : Access)
  deriving DecidableEq, Repr

/-- The AMF decision: answer, action and whether a Notification timer is started. -/
structure Decision where
  response : N1N2Response
  action : AmfAction
  startNotificationTimer : Bool
  deriving DecidableEq, Repr

/-- Registration of the UE over one access. -/
def registeredOn (c : AmfUeContext) (a : Access) : Bool := c.rm.get a == .registered

/-- The UE is CM-IDLE over one access. -/
def idleOn (c : AmfUeContext) (a : Access) : Bool := c.cm.get a == .idle

/-- The UE is registered over both accesses in the same PLMN. -/
def simultaneous (c : AmfUeContext) : Bool :=
  c.samePlmn && registeredOn c .threeGpp && registeredOn c .nonThreeGpp

/-- The AMF detects downlink data related to voice and may use the Voice Service Indication. -/
@[req "REQ-23502-4.2.3.3-058"]
def voiceIndication (c : AmfUeContext) (r : N1N2Request) : Bool := c.voiceFeature && r.voiceRelated

/-- The UE is CM-IDLE and the AMF must page, or answer that it cannot reach the UE. MICO UEs
are never paged. -/
def amfPageOrReject (c : AmfUeContext) : Decision :=
  if c.pagingBlocked then ⟨.pagingBlocked, .none, false⟩
  else if !c.reachable || c.mico then
    ⟨if c.asyncComm then .asyncInvoked
     else .ueNotReachable (!c.smfSubscribedReachability), .none, false⟩
  else ⟨.attemptingToReach, .page .threeGpp, false⟩

/-- The answer to the transfer request for a UE the AMF cannot page, and the received
message the AMF keeps in the UE context. -/
structure UnreachableAnswer where
  /-- The answer to the NF that sent the request. -/
  response : N1N2Response
  /-- The message stored for asynchronous type communication. -/
  storedRequest : Option N1N2Request
  deriving DecidableEq, Repr

/-- For a CM-IDLE UE that is not reachable for paging, the AMF answers "not reachable", or
performs asynchronous type communication: it stores the received message and answers that
asynchronous type communication is invoked. -/
@[req "REQ-23502-4.2.3.3-012"]
def amfAnswerUnreachable (c : AmfUeContext) (r : N1N2Request) : Option UnreachableAnswer :=
  if idleOn c r.pduAccess && (!c.reachable || c.mico) then
    some (if c.asyncComm then ⟨.asyncInvoked, some r⟩
      else ⟨.ueNotReachable (!c.smfSubscribedReachability), none⟩)
  else none

/-- In the rejection for an unreachable UE the AMF may include the indication that the SMF need not
trigger the transfer request again, if the SMF has not subscribed to the UE reachability event. -/
@[req "REQ-23502-4.2.3.3-014"]
def amfUnreachableRejection (smfSubscribedReachability includes : Bool) : N1N2Response :=
  .ueNotReachable (!smfSubscribedReachability && includes)

/-- While a Registration with AMF change is in progress, the old AMF may reject the transfer
request with the indication that it has been temporarily rejected. -/
@[req "REQ-23502-4.2.3.3-015"]
def amfMayRejectDuringAmfChange (c : AmfUeContext) (rejects : Bool) : Option N1N2Response :=
  if c.regWithAmfChange && rejects then some .temporarilyRejected else none

/-- The AMF may block the paging of a UE whose context holds Paging Restriction
Information, based on local policy and on that stored information. -/
@[req "REQ-23502-4.2.3.3-013"]
def amfBlocksPaging (storedRestriction : Option Nat) (localPolicyBlocks : Nat → Bool) : Bool :=
  storedRestriction.any localPolicyBlocks

/-- Handling of a `Namf_Communication_N1N2MessageTransfer` request by the AMF. -/
@[req "REQ-23502-4.2.3.3-002" "REQ-23502-4.2.3.3-003" "REQ-23502-4.2.3.3-031"]
def amfHandleN1N2 (c : AmfUeContext) (r : N1N2Request) : Decision :=
  if c.regWithAmfChange then ⟨.temporarilyRejected, .none, false⟩
  else if c.nonAllowedArea && !r.regulatoryPriority &&
      (!idleOn c r.pduAccess || (c.reachable && !c.mico)) then
    ⟨.reachableOnlyRegulatory, .none, false⟩
  else if !idleOn c r.pduAccess then ⟨.transferred, .deliver, false⟩
  else
    match r.pduAccess with
    | .threeGpp =>
      if simultaneous c && !idleOn c .nonThreeGpp && c.preferNotifyViaOther
          && !voiceIndication c r then
        ⟨.attemptingToReach, .nasNotify .nonThreeGpp, true⟩
      else amfPageOrReject c
    | .nonThreeGpp =>
      if simultaneous c then
        (if idleOn c .threeGpp then amfPageOrReject c
         else ⟨.attemptingToReach, .nasNotify .threeGpp, true⟩)
      else ⟨.ueNotReachable (!c.smfSubscribedReachability), .none, false⟩

/-- A NAS Notification message sent by the AMF. -/
structure NasNotification where
  /-- The access over which the message is sent to the UE. -/
  sentOver : Access
  /-- The Access Type the message contains: that of the PDU session. -/
  containsAccessType : Access
  /-- The AMF sets a Notification timer. -/
  setsNotificationTimer : Bool
  deriving DecidableEq, Repr

/-- The NAS Notification the AMF sends, if it decides to notify. -/
@[req "REQ-23502-4.2.3.3-059"]
def amfNasNotification (c : AmfUeContext) (r : N1N2Request) : Option NasNotification :=
  match (amfHandleN1N2 c r).action with
  | .nasNotify via => some ⟨via, r.pduAccess, (amfHandleN1N2 c r).startNotificationTimer⟩
  | _ => none

/-- A page is only sent over an access in which the UE is CM-IDLE. -/
theorem page_only_when_idle (c : AmfUeContext) (r : N1N2Request) (x : Access)
    (h : (amfHandleN1N2 c r).action = .page x) : c.cm.get x = .idle := by
  unfold amfHandleN1N2 amfPageOrReject at h
  cases hr : r.pduAccess <;> simp only [hr] at h <;> (repeat' split at h) <;>
    simp_all [idleOn]

/-- MICO UEs are not paged. -/
theorem mico_not_paged (c : AmfUeContext) (r : N1N2Request) (x : Access)
    (hm : c.mico = true) : (amfHandleN1N2 c r).action ≠ .page x := by
  intro h
  unfold amfHandleN1N2 amfPageOrReject at h
  cases hr : r.pduAccess <;> simp only [hr] at h <;> (repeat' split at h) <;>
    simp_all [idleOn]

/-- A UE that is not CM-IDLE over the access of the PDU session is never paged: the
message is delivered. -/
theorem connected_target_delivered (c : AmfUeContext) (r : N1N2Request)
    (hreg : c.regWithAmfChange = false) (ha : c.nonAllowedArea = false)
    (hc : idleOn c r.pduAccess = false) :
    (amfHandleN1N2 c r).action = .deliver := by
  unfold amfHandleN1N2
  simp [hreg, ha, hc]

/-- Every page is announced to the SMF with an immediate "attempting to reach" answer. -/
theorem page_answers_attempting (c : AmfUeContext) (r : N1N2Request) (x : Access)
    (h : (amfHandleN1N2 c r).action = .page x) :
    (amfHandleN1N2 c r).response = .attemptingToReach := by
  unfold amfHandleN1N2 amfPageOrReject at h ⊢
  cases hr : r.pduAccess <;> simp only [hr] at h ⊢ <;> (repeat' split at h) <;>
    (repeat' split at h) <;> (repeat' split) <;> simp_all [idleOn]

/-- An unreachable CM-IDLE UE (or a MICO UE) is answered with "not reachable", or with the
asynchronous communication indication. -/
theorem unreachable_answer (c : AmfUeContext) (hb : c.pagingBlocked = false)
    (hu : c.reachable = false ∨ c.mico = true) :
    (amfPageOrReject c).response =
      (if c.asyncComm then .asyncInvoked
       else .ueNotReachable (!c.smfSubscribedReachability)) := by
  unfold amfPageOrReject
  rcases hu with hu | hu <;> simp [hb, hu]

/-- A rejection for an unreachable UE indicates that the SMF need not re-trigger when it did
not subscribe to the UE reachability event. -/
theorem unreachable_need_not_retrigger (c : AmfUeContext) (hb : c.pagingBlocked = false)
    (hu : c.reachable = false ∨ c.mico = true) (ha : c.asyncComm = false) :
    (amfPageOrReject c).response = .ueNotReachable (!c.smfSubscribedReachability) := by
  rw [unreachable_answer c hb hu]
  simp [ha]

/-- Blocked paging sends no page and says so. -/
theorem blocked_paging_indication (c : AmfUeContext) (hb : c.pagingBlocked = true) :
    (amfPageOrReject c).response = .pagingBlocked ∧ (amfPageOrReject c).action = .none := by
  simp [amfPageOrReject, hb]

/-- A Registration with AMF change in progress yields a temporary rejection. -/
theorem reg_in_progress_rejects (c : AmfUeContext) (r : N1N2Request)
    (h : c.regWithAmfChange = true) :
    (amfHandleN1N2 c r).response = .temporarilyRejected := by
  simp [amfHandleN1N2, h]

/-- A reachable UE in a Non-Allowed Area is neither sent nor paged for a request that is not
for regulatory prioritized service (clause 4.2.3.3 step 3b). -/
theorem non_allowed_area_rejects (c : AmfUeContext) (r : N1N2Request)
    (ha : c.nonAllowedArea = true) (hp : r.regulatoryPriority = false)
    (hreach : c.reachable = true) (hm : c.mico = false) :
    (amfHandleN1N2 c r).action = .none := by
  unfold amfHandleN1N2
  cases hw : c.regWithAmfChange <;> simp [ha, hp, hreach, hm]

/-- Voice related downlink data for a reachable UE that is CM-IDLE over 3GPP access is
paged over 3GPP access, not notified through non-3GPP access. -/
@[req "REQ-23502-4.2.3.3-060"]
theorem voice_paged_over_threeGpp (c : AmfUeContext) (r : N1N2Request)
    (hv : voiceIndication c r = true) (hr : r.pduAccess = .threeGpp)
    (hi : c.cm.get .threeGpp = .idle) (hw : c.regWithAmfChange = false)
    (ha : c.nonAllowedArea = false) (hb : c.pagingBlocked = false)
    (hre : c.reachable = true) (hm : c.mico = false) :
    (amfHandleN1N2 c r).action = .page .threeGpp := by
  simp [amfHandleN1N2, amfPageOrReject, idleOn, hv, hr, hi, hw, ha, hb, hre, hm]

/-! ## SMF side -/

/-- The parts of a N1N2 message transfer built by the SMF. -/
structure N1N2Transfer where
  hasN1SmContainer : Bool
  hasN2SmInfo : Bool
  /-- The N1 SM container is related to the N2 SM information. -/
  related : Bool
  deriving DecidableEq, Repr

/-- The SMF does not include both containers unless they are related. -/
@[req "REQ-23502-4.2.3.3-009"]
def N1N2Transfer.wf (t : N1N2Transfer) : Bool :=
  !(t.hasN1SmContainer && t.hasN2SmInfo) || t.related

/-- Choices the SMF has after the AMF answer or the data notification. -/
inductive SmfChoice where
  | stopDataNotifications
  | discardBufferedDl
  | stopNotificationsAndDiscard
  | refrainFromN1N2
  | temporaryBuffering
  | forwardDlToSmf
  | reportUpSetupFailure
  deriving DecidableEq, Repr

/-- UPF notification/buffering actions available when the UE is unreachable or
reachable only for regulatory prioritized service without Extended Buffering,
or when paging is blocked. -/
@[req "REQ-23502-4.2.3.3-020" "REQ-23502-4.2.3.3-021"
  "REQ-23502-4.2.3.3-022" "REQ-23502-4.2.3.3-023"]
def smfUnreachableUpfAction (resp : N1N2Response) (extBuf : Bool) : SmfChoice → Bool
  | .stopDataNotifications | .discardBufferedDl | .stopNotificationsAndDiscard =>
    match resp with
    | .ueNotReachable _ | .reachableOnlyRegulatory => !extBuf
    | .pagingBlocked => true
    | _ => false
  | _ => false

/-- SMF refraining from further `Namf_Communication_N1N2MessageTransfer` requests
while the UE is unreachable (without Extended Buffering) or paging is blocked. -/
@[req "REQ-23502-4.2.3.3-024"]
def smfMayRefrainFromN1N2 (resp : N1N2Response) (extBuf : Bool) : Bool :=
  match resp with
  | .ueNotReachable _ | .reachableOnlyRegulatory => !extBuf
  | .pagingBlocked => true
  | _ => false

/-- SMF options to ask the UPF to discard DL data / suppress Data Notifications
or to report User Plane setup failure. -/
def smfUpfControlChoice : SmfChoice → Bool
  | .forwardDlToSmf | .reportUpSetupFailure => true
  | _ => false

/-- The notification of the SMF to the UPF that the User Plane set-up failed. -/
structure UpSetupFailureNotice where
  n4Session : Nat
  deriving DecidableEq, Repr

/-- The SMF may notify the UPF about the User Plane set-up failure. -/
@[req "REQ-23502-4.2.3.3-019"]
def smfNotifyUpfSetupFailure (notifies setupFailed : Bool) (n4Session : Nat) :
    Option UpSetupFailureNotice :=
  if notifies && setupFailed then some ⟨n4Session⟩ else none

/-- Whether the SMF may take a choice after an AMF answer; `extBuf` tells that Extended
Buffering applies. -/
@[req "REQ-23502-4.2.3.3-025"]
def smfMayChoose (resp : N1N2Response) (extBuf : Bool) : SmfChoice → Bool
  | .stopDataNotifications => smfUnreachableUpfAction resp extBuf .stopDataNotifications
  | .discardBufferedDl => smfUnreachableUpfAction resp extBuf .discardBufferedDl
  | .stopNotificationsAndDiscard =>
      smfUnreachableUpfAction resp extBuf .stopNotificationsAndDiscard
  | .refrainFromN1N2 => smfMayRefrainFromN1N2 resp extBuf
  | .temporaryBuffering =>
    match resp with
    | .temporarilyRejected => true
    | _ => false
  | .forwardDlToSmf => smfUpfControlChoice .forwardDlToSmf
  | .reportUpSetupFailure => smfUpfControlChoice .reportUpSetupFailure

/-- UPF instruction for downlink data when the SMF applies control plane buffering. -/
@[req "REQ-23502-4.2.3.3-018"]
def smfDlInstruction (controlPlaneBuffering : Bool) : DlHandling :=
  if controlPlaneBuffering then .forwardToSmf else .buffer

/-- Control plane buffering makes the UPF forward downlink data to the SMF. -/
theorem cp_buffering_forwards : smfDlInstruction true = .forwardToSmf := rfl

/-- With Extended Buffering the SMF may not stop buffering for an unreachable UE. -/
theorem no_discard_with_extended_buffering :
    smfMayChoose (.ueNotReachable false) true .discardBufferedDl = false := rfl

/-- Temporary buffering is only for temporarily rejected requests. -/
theorem temp_buffering_only_after_temp_reject (resp : N1N2Response) (e : Bool)
    (h : smfMayChoose resp e .temporaryBuffering = true) : resp = .temporarilyRejected := by
  cases resp <;> simp_all [smfMayChoose]

/-- SMF state for the temporary rejection handling. -/
inductive SmfGuard where
  | ready
  | guardRunning
  deriving DecidableEq, Repr

/-- Events of the SMF guard timer handling. -/
inductive SmfGuardEvent where
  | tempRejected
  | amfMessage (amf : Nat)
  deriving DecidableEq, Repr

/-- Outputs of the SMF guard timer handling. -/
inductive SmfGuardOut where
  | startGuardTimer
  | reinvoke (amf : Nat)
  deriving DecidableEq, Repr

/-- After a temporary rejection the SMF starts a guard timer; on a message from an AMF it
re-invokes the transfer towards that AMF. -/
@[req "REQ-23502-4.2.3.3-016" "REQ-23502-4.2.3.3-017"]
def smfGuardStep : SmfGuard → SmfGuardEvent → SmfGuard × Option SmfGuardOut
  | .ready, .tempRejected => (.guardRunning, some .startGuardTimer)
  | .guardRunning, .amfMessage a => (.ready, some (.reinvoke a))
  | s, _ => (s, none)

/-- The re-invocation goes to the AMF that sent the message. -/
theorem reinvoke_same_amf (s : SmfGuard) (a : Nat) (s' : SmfGuard) (o : SmfGuardOut)
    (h : smfGuardStep s (.amfMessage a) = (s', some o)) : o = .reinvoke a := by
  cases s <;> simp_all [smfGuardStep]

/-- A temporary rejection starts the guard timer. -/
theorem temp_reject_starts_guard :
    smfGuardStep .ready .tempRejected = (.guardRunning, some .startGuardTimer) := rfl

/-- Extended Buffering plan of the SMF. -/
structure ExtBufferingPlan where
  bufferingTime : Nat
  packetCount : Nat
  /-- The SMF sends further N1N2 transfers for subsequent downlink packets. -/
  furtherN1N2 : Bool
  stopNotifications : Bool
  deriving DecidableEq, Repr

/-- Build the plan from the Estimated Maximum Wait time, the SMF choice of time, the
Suggested Number of Downlink Packets (if configured) and a default count. -/
@[req "REQ-23502-4.2.3.3-029"]
def planExtendedBuffering (maxWait chosen : Nat) (suggested : Option Nat)
    (defaultCount : Nat) (stopDn : Bool) : ExtBufferingPlan :=
  ⟨max chosen maxWait, suggested.getD defaultCount, false, stopDn⟩

/-- The Extended Buffering time is at least the Estimated Maximum Wait time. -/
@[req "REQ-23502-4.2.3.3-030"]
theorem ext_buffering_time_ge (maxWait chosen : Nat) (s : Option Nat) (d : Nat) (b : Bool) :
    maxWait ≤ (planExtendedBuffering maxWait chosen s d b).bufferingTime := by
  simp only [planExtendedBuffering]; exact Nat.le_max_right _ _

/-- No additional N1N2 transfer is sent under Extended Buffering. -/
theorem ext_buffering_no_more_n1n2 (m c : Nat) (s : Option Nat) (d : Nat) (b : Bool) :
    (planExtendedBuffering m c s d b).furtherN1N2 = false := rfl

/-- The DL Buffering Suggested Packet Count, which may be derived from the Suggested Number of
Downlink Packets configuration parameter when it is available. -/
@[req "REQ-23502-4.2.3.3-028"]
def suggestedPacketCount (usesParameter : Bool) (suggested : Option Nat) (derived : Nat) : Nat :=
  if usesParameter then suggested.getD derived else derived

/-- The two ways of extended buffering. -/
inductive ExtBufferingOption where
  | storeInSmf (time : Nat)
  | failureIndicationToUpf (time : Nat) (suggestedCount : Option Nat)
  deriving DecidableEq, Repr

/-- With an Estimated Maximum Wait time from the AMF and Extended Buffering applying, the SMF may
store the data itself or send the UPF a failure indication with the buffering time and,
optionally, a suggested packet count. It may also do neither. -/
@[req "REQ-23502-4.2.3.3-026"]
def smfExtendedBufferingChoice (estimatedMaxWait : Option Nat) (applies acts bufferingInSmf : Bool)
    (chosen : Nat) (suggestedCount : Option Nat) : Option ExtBufferingOption :=
  match estimatedMaxWait with
  | some wait =>
    if applies && acts then
      some (if bufferingInSmf then .storeInSmf (max chosen wait)
        else .failureIndicationToUpf (max chosen wait) suggestedCount)
    else none
  | none => none

/-- While the SMF stores the downlink data for the Extended Buffering time, subsequent downlink
packets make it send no further Namf_Communication_N1N2MessageTransfer. -/
@[req "REQ-23502-4.2.3.3-027"]
def smfTransferOnSubsequentData (storingInSmf : Bool) (transfer : N1N2Transfer) :
    Option N1N2Transfer :=
  if storingInSmf then none else some transfer

/-! ## Notification timer, voice and priority paging -/

/-- Outcomes when the AMF Notification timer expires. -/
inductive NotifTimerOutcome where
  | pageViaThreeGpp
  | notifySmfNotReactivated
  deriving DecidableEq, Repr

/-- On expiry without Service Request the AMF takes the chosen alternative. -/
@[req "REQ-23502-4.2.3.3-068"]
def notificationTimerExpiry (serviceRequestReceived : Bool) (choice : NotifTimerOutcome) :
    Option NotifTimerOutcome :=
  if serviceRequestReceived then none else some choice

/-- Whether another page with priority is sent while waiting for the response to a page
sent without priority. -/
def repageWithPriority (sentWithPriority priorityArp : Bool) : Bool :=
  !sentWithPriority && priorityArp

/-- The AMF shall page again when a priority ARP arrives after an unprioritised page. -/
theorem priority_arp_repages : repageWithPriority false true = true := rfl

/-- A Paging message with a Paging Priority. -/
structure PriorityPage where
  ue : Nat
  pagingPriority : Nat
  deriving DecidableEq, Repr

/-- While it waits for the response to a page sent without Paging Priority, a transfer with a
priority service ARP makes the AMF send another page with the suitable Paging Priority. -/
@[req "REQ-23502-4.2.3.3-036"]
def amfRepage (waitingForResponse sentWithPriority priorityArp : Bool) (ue pagingPriority : Nat) :
    Option PriorityPage :=
  if waitingForResponse && repageWithPriority sentWithPriority priorityArp then
    some ⟨ue, pagingPriority⟩
  else none

/-- Further priority paging for a subsequent message is a local policy decision. -/
def subsequentPriorityPaging (sameOrHigher localPolicy : Bool) : Bool :=
  sameOrHigher && localPolicy

/-- For a subsequent transfer of the same or a higher priority (an ARP priority level that is not
larger), the AMF may determine from local policy whether to page again with the suitable Paging
Priority. -/
@[req "REQ-23502-4.2.3.3-037"]
def amfSubsequentPriorityPage (previousArpLevel newArpLevel : Nat)
    (localPolicy : Nat → Nat → Bool) (ue pagingPriority : Nat) : Option PriorityPage :=
  if newArpLevel ≤ previousArpLevel && localPolicy ue newArpLevel then some ⟨ue, pagingPriority⟩
  else none

/-- Follow-up AMF actions after a successful network triggered Service Request. -/
inductive AmfFollowUp where
  | ueConfigUpdateNewGuti
  deriving DecidableEq, Repr

/-- If the AMF paged the UE it initiates the UE Configuration Update to assign a new 5G-GUTI. -/
def followUpAfterService (paged : Bool) : List AmfFollowUp :=
  if paged then [.ueConfigUpdateNewGuti] else []

/-- The AMF may trigger the procedure before sending a UE Configuration Update when the UE
is CM-IDLE over some access. -/
def mayTriggerBeforeUeConfigUpdate (c : AmfUeContext) : Bool :=
  idleOn c .threeGpp || idleOn c .nonThreeGpp

/-- A paged UE gets a new 5G-GUTI. -/
theorem paged_assigns_guti : followUpAfterService true = [.ueConfigUpdateNewGuti] := rfl

/-- A PDU session with its URLLC property. -/
structure PduSessionInfo where
  id : Nat
  urllc : Bool
  deriving DecidableEq, Repr

/-- User plane activation at a Service Request from 3GPP access in CM-IDLE: the requested
sessions and all URLLC sessions. -/
def sessionsToActivate (all : List PduSessionInfo) (requested : List Nat) : List Nat :=
  (all.filter fun s => s.urllc || requested.contains s.id).map (·.id)

/-- When the UE initiates the Service Request from 3GPP access in CM-IDLE, the user plane of every
URLLC session is activated with that of the requested ones. -/
@[req "REQ-23502-4.2.3.3-069"]
def serviceRequestActivation (from3gpp wasIdle : Bool) (all : List PduSessionInfo)
    (requested : List Nat) : List Nat :=
  if from3gpp && wasIdle then sessionsToActivate all requested else requested

/-- Every URLLC session is activated. -/
theorem urllc_activated (all : List PduSessionInfo) (requested : List Nat)
    (s : PduSessionInfo) (hs : s ∈ all) (hu : s.urllc = true) :
    s.id ∈ sessionsToActivate all requested := by
  unfold sessionsToActivate
  exact List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨hs, by simp [hu]⟩, rfl⟩

/-! ## N2 Paging message and paging strategies -/

/-- Radio access technology of the current UE connection. -/
inductive PagingRat where
  | nr
  | eutra
  deriving DecidableEq, Repr

/-- The Paging DRX length follows the accepted UE specific DRX of the current RAT. -/
@[req "REQ-23502-4.2.3.3-032"]
def pagingDrx (rat : PagingRat) (nrDrx eutraDrx : Nat) : Nat :=
  match rat with
  | .nr => nrDrx
  | .eutra => eutraDrx

/-- Inputs the AMF uses to build the N2 Paging messages. -/
structure PagingInputs where
  registeredNodes : List Nat
  /-- Nodes that served the UE last. -/
  lastServingNodes : List Nat := []
  /-- Information On Recommended Cells And NG-RAN nodes: node and its cells. -/
  recommended : Option (List (Nat × List Nat)) := none
  attemptCount : Nat
  ceAssistance : Option Nat := none
  ecRestricted : Bool := false
  peips : Option Nat := none
  lpwusps : Option Nat := none
  wus : Option Nat := none
  cag : Option Nat := none
  drx : Nat
  voice : Bool := false
  priority : Option Nat := none
  deriving DecidableEq, Repr

/-- One NGAP Paging message sent to one NG-RAN node. -/
structure NgapPaging where
  node : Nat
  recommendedCells : List Nat
  attemptCount : Option Nat
  ceAssistance : Option Nat
  peips : Option Nat
  lpwusps : Option Nat
  wus : Option Nat
  cag : Option Nat
  drx : Nat
  voice : Bool
  priority : Option Nat
  deriving DecidableEq, Repr

/-- The NG-RAN nodes to page: those of the recommended information if available, otherwise
the nodes that served the UE last, otherwise all registered nodes. -/
@[req "REQ-23502-4.2.3.3-045" "REQ-23502-4.2.3.3-046"]
def pagingNodes (p : PagingInputs) : List Nat :=
  match p.recommended with
  | some l => l.map (·.1)
  | none => if p.lastServingNodes.isEmpty then p.registeredNodes else p.lastServingNodes

/-- Recommended cells conveyed to one node. -/
def cellsFor (p : PagingInputs) (n : Nat) : List Nat :=
  match p.recommended with
  | some l => (l.find? fun e => e.1 == n).map (·.2) |>.getD []
  | none => []

/-- The recommended information available in the AMF determines the nodes to page, and the AMF may
convey the recommended cells of a node to it. -/
@[req "REQ-23502-4.2.3.3-049"]
def pagingWithRecommendedCells (conveys : Bool) (p : PagingInputs) : List (Nat × List Nat) :=
  (pagingNodes p).map fun n => (n, if conveys then cellsFor p n else [])

/-- The N2 Paging messages, one per node selected from the recommended information, each
with the recommended cells of that node. -/
@[req "REQ-23502-4.2.3.3-047" "REQ-23502-4.2.3.3-051"]
def buildPaging (p : PagingInputs) : List NgapPaging :=
  (pagingNodes p).map fun n =>
    ⟨n, cellsFor p n, some p.attemptCount,
      if p.ecRestricted then none else p.ceAssistance,
      p.peips, p.lpwusps, p.wus, p.cag, p.drx, p.voice, p.priority⟩

/-- The N2 Paging messages when the AMF may include (`includes`) the WUS Assistance
Information it has available. -/
@[req "REQ-23502-4.2.3.3-053"]
def amfPagingWithWus (includes : Bool) (available : Option Nat) (p : PagingInputs) :
    List NgapPaging :=
  buildPaging { p with wus := if includes then available else none }

/-- The AMF may include the paging attempt count in the N2 Paging messages. -/
@[req "REQ-23502-4.2.3.3-050"]
def pagingWithAttemptCount (includes : Bool) (p : PagingInputs) : List NgapPaging :=
  if includes then buildPaging p
  else (buildPaging p).map fun m => { m with attemptCount := none }

/-- Assigned PEIPS or LP-WUSPS Assistance Information is provided in every Paging message. -/
@[req "REQ-23502-4.2.3.3-038"]
theorem assistance_provided (p : PagingInputs) :
    ∀ m ∈ buildPaging p, m.peips = p.peips ∧ m.lpwusps = p.lpwusps := by
  intro m hm
  simp only [buildPaging, List.mem_map] at hm
  obtain ⟨n, _, rfl⟩ := hm
  exact ⟨rfl, rfl⟩

/-- The paging attempt count is the same for all selected nodes. -/
@[req "REQ-23502-4.2.3.3-051"]
theorem attempt_count_uniform (p : PagingInputs) :
    ∀ m ∈ buildPaging p, m.attemptCount = some p.attemptCount := by
  intro m hm
  simp only [buildPaging, List.mem_map] at hm
  obtain ⟨n, _, rfl⟩ := hm
  rfl

/-- Paging Assistance Data for CE capable UE goes to all nodes when EC is not restricted. -/
@[req "REQ-23502-4.2.3.3-052"]
theorem ce_assistance_included (p : PagingInputs) (h : p.ecRestricted = false) :
    ∀ m ∈ buildPaging p, m.ceAssistance = p.ceAssistance := by
  intro m hm
  simp only [buildPaging, List.mem_map] at hm
  obtain ⟨n, _, rfl⟩ := hm
  simp [h]

/-- Assigned PEIPS Assistance Information is provided in every message. -/
theorem peips_provided (p : PagingInputs) :
    ∀ m ∈ buildPaging p, m.peips = p.peips := by
  intro m hm
  simp only [buildPaging, List.mem_map] at hm
  obtain ⟨n, _, rfl⟩ := hm
  rfl

/-- With recommended-cell information the paged nodes are exactly the recommended nodes. -/
theorem paged_nodes_from_recommended (p : PagingInputs) (l : List (Nat × List Nat))
    (h : p.recommended = some l) :
    ∀ m ∈ buildPaging p, ∃ e ∈ l, e.1 = m.node := by
  intro m hm
  simp only [buildPaging, List.mem_map, pagingNodes, h] at hm
  obtain ⟨n, ⟨e, he, rfl⟩, rfl⟩ := hm
  exact ⟨e, he, rfl⟩

/-- Cells in which an NG-eNB broadcasts the Wake Up Signal. -/
@[req "REQ-23502-4.2.3.3-057"]
def wusCells (hasRecommendedAssistance : Bool) (lastUsedCell : Nat) : List Nat :=
  if hasRecommendedAssistance then [lastUsedCell] else []

/-- Paging strategy selection key. -/
structure PagingKey where
  dnn : String
  ppi : Option Nat
  arp : Nat
  fiveQi : Nat
  deriving DecidableEq, Repr

/-- Paging strategy parameters. -/
structure PagingStrategy where
  retransmitInterval : Nat
  maxRetransmissions : Nat
  skipOnHighLoad : Bool
  subAreaFirst : Bool
  deriving DecidableEq, Repr

/-- The strategy configured for a combination of DNN, PPI, ARP and 5QI. -/
@[req "REQ-23502-4.2.3.3-033"]
def strategyFor (table : List (PagingKey × PagingStrategy)) (k : PagingKey)
    (dflt : PagingStrategy) : PagingStrategy :=
  ((table.find? fun e => decide (e.1 = k)).map (·.2)).getD dflt

/-- A configured combination selects its configured strategy. -/
theorem strategyFor_head (k : PagingKey) (s d : PagingStrategy)
    (rest : List (PagingKey × PagingStrategy)) : strategyFor ((k, s) :: rest) k d = s := by
  simp [strategyFor]

/-- Whether the Paging message is sent to the (R)AN nodes under the AMF load. -/
@[req "REQ-23502-4.2.3.3-042"]
def pagingSendAllowed (s : PagingStrategy) (highLoad : Bool) : Bool :=
  !(s.skipOnHighLoad && highLoad)

/-- Tracking areas of an attempt: sub-area first, then all registered TAs. -/
@[req "REQ-23502-4.2.3.3-043"]
def pagingAreas (s : PagingStrategy) (lastKnown : Nat) (registered : List Nat)
    (attempt : Nat) : List Nat :=
  if s.subAreaFirst && attempt == 0 then [lastKnown] else registered

/-- Retransmission after no UE response: interval to wait, while attempts remain. -/
@[req "REQ-23502-4.2.3.3-041"]
def nextPagingAttempt (s : PagingStrategy) (attempts : Nat) : Option Nat :=
  if attempts ≤ s.maxRetransmissions then some s.retransmitInterval else none

/-- Without a response from the UE to the Paging Request, the AMF may page again as the paging
strategy says (`applies` is the AMF's choice to apply it). -/
@[req "REQ-23502-4.2.3.3-061"]
def furtherPaging (responded applies : Bool) (s : PagingStrategy) (attempts : Nat) :
    Option Nat :=
  if !responded && applies then nextPagingAttempt s attempts else none

/-- A paging strategy combines whether to send under load, the tracking areas of the attempt and
the retransmission. `none` means that the Paging message is not sent. -/
@[req "REQ-23502-4.2.3.3-040"]
def applyPagingStrategy (s : PagingStrategy) (highLoad : Bool) (lastKnown : Nat)
    (registered : List Nat) (attempt : Nat) : Option (List Nat × Option Nat) :=
  if pagingSendAllowed s highLoad then
    some (pagingAreas s lastKnown registered attempt, nextPagingAttempt s attempt)
  else none

/-! ## UE side -/

/-- Indications received by the UE. -/
inductive UeIndication where
  /-- Paging over 3GPP access for a PDU session of the given access type. -/
  | paging (accessType : Access)
  /-- NAS Notification received over one access, naming an access type. -/
  | nasNotification (via accessType : Access)
  deriving DecidableEq, Repr

/-- Reactions of the UE. -/
inductive NwUeReaction where
  | serviceRequest (over : Access) (withAllowedList : Bool)
  | connectionResume
  | stopBackoffThenServiceRequest (over : Access)
  | ignore
  deriving DecidableEq, Repr

/-- UE reaction to a paging request over 3GPP access (for a 3GPP or non-3GPP session). -/
@[req "REQ-23502-4.2.3.3-062" "REQ-23502-4.2.3.3-065" "REQ-23502-4.2.4.3-002"]
def ueOnPaging (cm : DualCmState) (ciotSuspended backoffRunning nonThreeGppAvailable : Bool) :
    Access → NwUeReaction
  | .threeGpp =>
    if cm.threeGpp == .idle then
      (if ciotSuspended then .connectionResume else .serviceRequest .threeGpp false)
    else .ignore
  | .nonThreeGpp =>
    if cm.threeGpp == .idle && cm.nonThreeGpp == .idle then
      (if backoffRunning && nonThreeGppAvailable then
        .stopBackoffThenServiceRequest .nonThreeGpp
       else .serviceRequest .threeGpp true)
    else .ignore

/-- The List Of Allowed PDU Sessions of the Service Request a UE, CM-IDLE over both
accesses, initiates when paged for a non-3GPP PDU session: among its non-3GPP sessions
(PDU Session ID and S-NSSAI), those the UE policies allow, whose S-NSSAI is in the Allowed or
Partially Allowed NSSAI and is available in the serving cell. `none` when the UE is not
CM-IDLE over both accesses. -/
@[req "REQ-23502-4.2.3.3-063"]
def ueAllowedOnPaging (cm : DualCmState) (sessions : List (Nat × Nat))
    (policyAllows : Nat → Bool) (allowedNssai partlyAllowedNssai : List Nat)
    (availableInCell : Nat → Bool) : Option (List Nat) :=
  if cm.threeGpp == .idle && cm.nonThreeGpp == .idle then
    some ((sessions.filter fun p => policyAllows p.1 &&
      (allowedNssai.contains p.2 || partlyAllowedNssai.contains p.2) &&
      availableInCell p.2).map (·.1))
  else none

/-- The List Of Allowed PDU Sessions of the Service Request a UE, CM-IDLE over non-3GPP access and
CM-CONNECTED over 3GPP access, initiates on a NAS Notification over 3GPP access naming non-3GPP
access: the non-3GPP sessions (PDU Session ID and S-NSSAI) that the UE policies allow and whose
S-NSSAI is allowed or partially allowed and available in the serving cell, possibly none. -/
@[req "REQ-23502-4.2.3.3-064"]
def ueAllowedOnNotification (cm : DualCmState) (sessions : List (Nat × Nat))
    (policyAllows : Nat → Bool) (allowedNssai partlyAllowedNssai : List Nat)
    (availableInCell : Nat → Bool) : Option (List Nat) :=
  if cm.nonThreeGpp == .idle && cm.threeGpp != .idle then
    some ((sessions.filter fun p => policyAllows p.1 &&
      (allowedNssai.contains p.2 || partlyAllowedNssai.contains p.2) &&
      availableInCell p.2).map (·.1))
  else none

/-- UE reaction to a NAS Notification received over one access naming the other access. -/
@[req "REQ-23502-4.2.3.3-066"]
def ueOnNasNotification (cm : DualCmState) (threeGppAvailable : Bool) :
    Access → Access → NwUeReaction
  | .threeGpp, .nonThreeGpp =>
    if cm.nonThreeGpp == .idle && cm.threeGpp != .idle then .serviceRequest .threeGpp true
    else .ignore
  | .nonThreeGpp, .threeGpp =>
    if cm.threeGpp == .idle && cm.nonThreeGpp != .idle && threeGppAvailable then
      .serviceRequest .threeGpp false
    else .ignore
  | _, _ => .ignore

/-- The UE reaction to a paging request or a NAS Notification. -/
def ueOnIndication (cm : DualCmState) (ciotSuspended backoffRunning nonThreeGppAvailable
    threeGppAvailable : Bool) : UeIndication → NwUeReaction
  | .paging a => ueOnPaging cm ciotSuspended backoffRunning nonThreeGppAvailable a
  | .nasNotification via a => ueOnNasNotification cm threeGppAvailable via a

/-- A CM-IDLE UE paged on 3GPP access starts the UE Triggered Service Request. -/
theorem ue_idle_paged_requests_service (cm : DualCmState) (b n t : Bool)
    (h : cm.threeGpp = .idle) :
    ueOnIndication cm false b n t (.paging .threeGpp) = .serviceRequest .threeGpp false := by
  simp [ueOnIndication, ueOnPaging, h]

/-- A UE idle on both accesses paged for non-3GPP access sends the allowed list over 3GPP. -/
theorem ue_both_idle_allowed_list (cm : DualCmState) (c n t : Bool)
    (h3 : cm.threeGpp = .idle) (hn : cm.nonThreeGpp = .idle) :
    ueOnIndication cm c false n t (.paging .nonThreeGpp) = .serviceRequest .threeGpp true := by
  simp [ueOnIndication, ueOnPaging, h3, hn]

end FiveGLean.TS23502
