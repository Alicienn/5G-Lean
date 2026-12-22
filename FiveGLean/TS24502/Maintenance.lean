/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24502.Establishment
import FiveGLean.TS24502.QosInfo

/-!
# TS 24.502 clauses 7.3.2.3 and 7.4 to 7.11: rejection and security association management

The IKE SA with its child SAs as one end sees it, and the procedures that act on it:
establishment rejection with back-off, IKE SA deletion, child SA creation, modification and
deletion, liveness checks and rekeying. "Gateway" is the N3IWF or the TNGF.
-/

namespace FiveGLean.TS24502.Maintenance

open FiveGLean.Spec FiveGLean.Core FiveGLean.TS24502 FiveGLean.TS24502.Establishment
open FiveGLean.TS24502.Transport (Sender)

/-! ## State -/

structure ChildSa where
  pduSessionId : Nat
  qfis : List (Fin 64)
  dscp : Option UInt8 := none
  isDefault : Bool := false
  isSignalling : Bool := false
  /-- ESP SPI allocated by the UE (inbound at the UE). -/
  ueSpi : Nat
  /-- ESP SPI allocated by the gateway. -/
  gwSpi : Nat
  deriving DecidableEq, Repr

structure IkeSa where
  ueSpi : Nat
  gwSpi : Nat
  children : List ChildSa
  deriving DecidableEq, Repr

/-- What an end reports to its own upper layers or to the AMF. -/
inductive Indication where
  /-- UE: access stratum connection released, told to the upper layers. -/
  | upperLayerReleased
  /-- Gateway: access stratum connection released, told to the AMF. -/
  | amfReleased
  | upperLayerError (error : Nat)
  | pduSessionSetupFailed (pduSessionId : Nat)
  deriving DecidableEq, Repr

def releaseIndication : Sender → Indication
  | .ue => .upperLayerReleased
  | .gateway => .amfReleased

/-- The state of one end: the IKE SA, if any. -/
abbrev Peer := Option IkeSa

/-- Discarding all states of an IKE SA discards all its child SAs. -/
def discard (s : Sender) : Peer → Peer × List Indication
  | some _ => (none, [releaseIndication s])
  | none => (none, [])

theorem discard_no_sa (s : Sender) (p : Peer) : (discard s p).1 = none := by
  cases p <;> rfl

/-! ## IKE SA establishment not accepted (7.3.2.3, 7.3A.3.3) -/

/-- The IKE_AUTH response of a rejected establishment. -/
inductive Rejection where
  | congestion (timer : Option FiveGLean.TS24501.IE.Common2.GprsTimer3)
  | other (errorType : Nat)
  deriving DecidableEq, Repr

/-- The gateway rejects because of the AMF's OVERLOAD START with CONGESTION and
N3GPP_BACKOFF_TIMER, unless the UE is exempted as MPS priority. -/
@[req "REQ-24502-7.3.2.3-002" "REQ-24502-7.3.2.3-003" "REQ-24502-7.3.2.3-004"]
def gatewayOverloadDecision (p : PriorityContext) (overloadStarted mpsPriority : Bool)
    (timer : FiveGLean.TS24501.IE.Common2.GprsTimer3) : Option Rejection :=
  if mayReject p (mayPrioritise p mpsPriority) overloadStarted then some (.congestion (some timer))
  else none

theorem no_overload_no_rejection (p : PriorityContext) (m : Bool)
    (t : FiveGLean.TS24501.IE.Common2.GprsTimer3) :
    gatewayOverloadDecision p false m t = none := by
  simp [gatewayOverloadDecision, mayReject]

/-- The value of a received back-off timer. -/
inductive Backoff where
  | zero | deactivated | running (seconds : Nat)
  deriving DecidableEq, Repr

/-- The UE's retry restriction towards one N3IWF. -/
inductive Retry where
  /-- Tw3 running: no retry to the same N3IWF. -/
  | tw3 (seconds : Nat)
  /-- Deactivated timer: no retry to the same N3IWF. -/
  | barred
  /-- May retry, any N3IWF of the same PLMN. -/
  | allowed
  deriving DecidableEq, Repr

/-- Tw3 starts with a positive value; a deactivated value bars; zero allows retrying. -/
@[req "REQ-24502-7.3.2.3-007" "REQ-24502-7.3.2.3-013" "REQ-24502-7.3.2.3-018"]
def retryAfter : Backoff → Retry
  | .zero => .allowed
  | .deactivated => .barred
  | .running s => .tw3 s

inductive RetryEvent where
  | tw3Expiry | switchOff | uiccRemoved | emergencyAttempt
  /-- An S-NSSAI not in the requested NSSAI given to the N3IWF before is needed. -/
  | newSnssaiNeeded
  deriving DecidableEq, Repr

/-- The events that lift the restriction. -/
@[req "REQ-24502-7.3.2.3-008" "REQ-24502-7.3.2.3-009" "REQ-24502-7.3.2.3-010" "REQ-24502-7.3.2.3-011"]
def liftedByTw3 (e : RetryEvent) : Bool :=
  match e with
  | .tw3Expiry | .switchOff | .uiccRemoved | .emergencyAttempt | .newSnssaiNeeded => true

@[req "REQ-24502-7.3.2.3-012" "REQ-24502-7.3.2.3-014" "REQ-24502-7.3.2.3-015" "REQ-24502-7.3.2.3-016"]
def liftedWhenBarred : RetryEvent → Bool
  | .tw3Expiry => false
  | _ => true

@[req "REQ-24502-7.3.2.3-017"]
def retryOn (r : Retry) (e : RetryEvent) : Retry :=
  match r with
  | .tw3 s => if liftedByTw3 e then .allowed else .tw3 s
  | .barred => if liftedWhenBarred e then .allowed else .barred
  | .allowed => .allowed

theorem barred_survives_timer : retryOn .barred .tw3Expiry = .barred := rfl

structure RejectionOutcome where
  peer : Peer
  indications : List Indication
  eapTerminated : Bool
  retry : Option Retry
  deriving DecidableEq, Repr

/-- The UE's handling of the rejecting IKE_AUTH response. For an error other than
CONGESTION the error is passed to the upper layer with the NAS messages; for CONGESTION,
after authenticating the network, the IKE SA is discarded, the release indicated and the
back-off applied. A started EAP-5G session is terminated locally. -/
@[req "REQ-24502-7.3.2.3-001" "REQ-24502-7.3.2.3-005" "REQ-24502-7.3.2.3-006" "REQ-24502-7.3.2.3-019"]
def ueOnRejection (peer : Peer) (eapStarted networkAuthenticated : Bool) (value : Backoff)
    (r : Rejection) : RejectionOutcome :=
  match r with
  | .other e => ⟨peer, [.upperLayerError e], eapStarted, none⟩
  | .congestion _ =>
    if networkAuthenticated then
      let d := discard .ue peer
      ⟨d.1, d.2, eapStarted, some (retryAfter value)⟩
    else ⟨peer, [], eapStarted, none⟩

/-- Over trusted access the same procedure applies with the TNGF. -/
@[req "REQ-24502-7.3A.3.3-001"]
def ueOnRejectionTrusted := ueOnRejection

theorem congestion_discards (peer : Peer) (e : Bool) (v : Backoff) (t) :
    (ueOnRejection peer e true v (.congestion t)).peer = none := by
  simp [ueOnRejection, discard_no_sa]

/-! ## IKE SA deletion (7.4) -/

/-- The Delete payload: Protocol ID and SPIs. -/
structure DeletePayload where
  protocolId : Nat
  spis : List Nat
  deriving DecidableEq, Repr

/-- IKE SA deletion: Protocol ID "1" and no SPI, covering the IKE SA and all the ESP SAs
negotiated in it. -/
@[req "REQ-24502-7.4.2.1-002" "REQ-24502-7.4.2.1-003" "REQ-24502-7.4.3.1-002" "REQ-24502-7.4.3.1-003"]
def ikeDeletePayload : DeletePayload := ⟨1, []⟩

/-- Either end may initiate the deletion. -/
@[req "REQ-24502-7.4.1-001"]
def deletionInitiators : List Sender := [.ue, .gateway]

/-- The initiator sends an INFORMATIONAL request with the Delete payload. -/
@[req "REQ-24502-7.4.2.1-001" "REQ-24502-7.4.3.1-001"]
def initiateIkeDeletion (_ : Sender) (p : Peer) : Option DeletePayload :=
  p.map fun _ => ikeDeletePayload

/-- The result at the receiver of an accepted deletion: an empty response, then the IKE SA
and every child SA are closed and the release indicated. -/
structure IkeDeleteResult where
  sendEmptyResponse : Bool
  peer : Peer
  indications : List Indication
  deriving DecidableEq, Repr

@[req "REQ-24502-7.4.2.2-001" "REQ-24502-7.4.2.2-002" "REQ-24502-7.4.2.2-003" "REQ-24502-7.4.3.2-001"]
def onIkeDeleteRequest (receiver : Sender) (accept : Bool) (p : Peer) : IkeDeleteResult :=
  if accept then
    let d := discard receiver p
    ⟨true, d.1, d.2⟩
  else ⟨false, p, []⟩

/-- The initiator closes the IKE SA and all child SAs on the response. -/
@[req "REQ-24502-7.4.2.2-004" "REQ-24502-7.4.2.2-005" "REQ-24502-7.4.3.2-004" "REQ-24502-7.4.3.2-005"]
def onIkeDeleteResponse (initiatorSide : Sender) (p : Peer) := discard initiatorSide p

@[req "REQ-24502-7.4.3.2-002" "REQ-24502-7.4.3.2-003"]
theorem accepted_deletion_closes_all (receiver : Sender) (p : Peer) :
    (onIkeDeleteRequest receiver true p).peer = none ∧
      (onIkeDeleteRequest receiver true p).indications =
        (if p.isSome then [releaseIndication receiver] else []) := by
  cases p <;> simp [onIkeDeleteRequest, discard]

/-- No response to the deletion request: the initiator discards all states anyway and
indicates the release. -/
@[req "REQ-24502-7.4.2.3-001" "REQ-24502-7.4.2.3-002" "REQ-24502-7.4.3.3-001" "REQ-24502-7.4.3.3-002"]
def onDeleteTimeout (initiatorSide : Sender) (p : Peer) := discard initiatorSide p

theorem gateway_timeout_informs_amf (sa : IkeSa) :
    onDeleteTimeout .gateway (some sa) = (none, [.amfReleased]) := rfl

/-! ## User plane child SA creation (7.5) -/

/-- The child SA creation request of the gateway. -/
structure CreateChildRequest where
  upAddress : IpAddr
  qosInfo : QosInfo
  gwSpi : Nat
  useTransportMode : Bool := false
  deriving DecidableEq, Repr

/-- The gateway groups the QoS flows of a PDU session into child SAs from local policy and
the QoS profiles; grouping is a parameter. Exactly one of the child SAs is the default
one. -/
structure Grouping where
  groups : List (List (Fin 64))
  defaultIndex : Fin groups.length

/-- The child SAs of a PDU session, one per group; only the chosen one is the default. -/
@[req "REQ-24502-7.5.1-001" "REQ-24502-7.5.1-002" "REQ-24502-4.4.2.2-001" "REQ-24502-4.4.2.2-002"]
def childSpecs (pdu : Nat) (g : Grouping) : List (Nat × List (Fin 64) × Bool) :=
  g.groups.mapIdx fun i qfis => (pdu, qfis, i == g.defaultIndex.val)

theorem countP_mapIdx_default {α : Type} (l : List α) (k : Nat) (h : k < l.length) :
    (l.mapIdx fun i x => (x, i == k)).countP (·.2) = 1 := by
  induction l generalizing k with
  | nil => simp at h
  | cons a l ih =>
    rw [List.mapIdx_cons]
    cases k with
    | zero =>
      have : (l.mapIdx fun i x => (x, i + 1 == 0)).countP (·.2) = 0 := by
        rw [List.countP_eq_zero]
        intro p hp
        obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hp
        simp
      simp [this]
    | succ k =>
      have := ih k (by simpa using h)
      simpa [List.countP_cons, Nat.succ_inj] using this

/-- One and only one default child SA per PDU session. -/
@[req "REQ-24502-7.5.2-008" "REQ-24502-7.5.2-007"]
theorem one_default_child (pdu : Nat) (g : Grouping) :
    (childSpecs pdu g).countP (·.2.2) = 1 := by
  have h := countP_mapIdx_default g.groups g.defaultIndex.val g.defaultIndex.isLt
  have e : childSpecs pdu g =
      (g.groups.mapIdx fun i x => (x, i == g.defaultIndex.val)).map (fun p => (pdu, p.1, p.2)) := by
    apply List.ext_getElem <;> simp [childSpecs]
  rw [e, List.countP_map]
  exact h

/-- The CREATE_CHILD_SA request: UP_IPx_ADDRESS, 5G_QOS_INFO (PDU session ID, QFIs,
optional DSCP, default indication, Additional QoS Information) and a match-all traffic
selector. Trusted access requires the Additional QoS Information. -/
@[req "REQ-24502-7.5.2-001" "REQ-24502-7.5.2-002" "REQ-24502-7.5.2-003" "REQ-24502-7.5.2-004"]
def createRequest (a : Access) (up : IpAddr) (q : QosInfo) (spi : Nat) : Option CreateChildRequest :=
  match a, q.additional with
  | .trusted, none => none
  | _, _ => some ⟨up, q, spi, false⟩

@[req "REQ-24502-7.5.2-005" "REQ-24502-7.5.2-006" "REQ-24502-7.5.2-009"]
theorem trusted_needs_additional_qos (up : IpAddr) (q : QosInfo) (spi : Nat)
    (r : CreateChildRequest) (h : createRequest .trusted up q spi = some r) :
    r.qosInfo.additional.isSome ∧ r.qosInfo = q := by
  cases hq : q.additional with
  | none => simp [createRequest, hq] at h
  | some a => simp [createRequest, hq] at h; subst h; simp [hq]

/-- How the UE's QoS reservation over non-3GPP access went. -/
inductive Reservation where
  | notAttempted | succeeded | failed
  deriving DecidableEq, Repr

/-- The UE's CREATE_CHILD_SA response. -/
inductive CreateResponse where
  /-- No error Notify payload and no USE_TRANSPORT_MODE. -/
  | accept (ueSpi : Nat)
  | reject (errorType : Nat)
  deriving DecidableEq, Repr

structure CreateResult where
  peer : Peer
  response : CreateResponse
  /-- Non-3GPP access resources reserved for the child SA. -/
  reserved : Bool
  deriving Repr

/-- The child SA the UE creates from the request: PDU session ID, QFIs, DSCP and default
indication of the 5G_QOS_INFO payload. -/
@[req "REQ-24502-7.5.3-002" "REQ-24502-7.5.3-003" "REQ-24502-7.5.3-004" "REQ-24502-7.5.3-005"]
def childOfRequest (r : CreateChildRequest) (ueSpi : Nat) : ChildSa :=
  { pduSessionId := r.qosInfo.pduSessionId.toNat, qfis := r.qosInfo.qfis, dscp := r.qosInfo.dscp,
    isDefault := r.qosInfo.isDefault, ueSpi, gwSpi := r.gwSpi }

/-- The UE accepts or rejects a child SA. A failed reservation of the resources asked by the
Additional QoS Information is reported as NO_RESOURCES_OVER_N3GPP; in trusted access the UE
has to reserve, in untrusted access it may. An accepting response carries no error Notify
and never USE_TRANSPORT_MODE. -/
@[req "REQ-24502-7.5.3-001" "REQ-24502-7.5.3-006" "REQ-24502-7.5.3-007" "REQ-24502-7.5.3-008"]
def ueOnCreateChild (a : Access) (acceptable : Bool) (rsv : Reservation) (errorType ueSpi : Nat)
    (sa : IkeSa) (r : CreateChildRequest) : CreateResult :=
  if rsv = .failed ∧ r.qosInfo.additional.isSome then
    ⟨some sa, .reject noResourcesOverN3gppType, false⟩
  else if acceptable then
    ⟨some { sa with children := childOfRequest r ueSpi :: sa.children }, .accept ueSpi,
      match a with
      | .trusted => r.qosInfo.additional.isSome
      | .untrusted => r.qosInfo.additional.isSome && rsv == .succeeded⟩
  else ⟨some sa, .reject errorType, false⟩

@[req "REQ-24502-7.5.3-009" "REQ-24502-7.5.4-001" "REQ-24502-7.5.4-002" "REQ-24502-7.5.4-003"]
theorem failed_reservation_reported (a : Access) (b : Bool) (e u : Nat) (sa : IkeSa)
    (r : CreateChildRequest) (h : r.qosInfo.additional.isSome) :
    (ueOnCreateChild a b .failed e u sa r).response = .reject noResourcesOverN3gppType ∧
      (ueOnCreateChild a b .failed e u sa r).peer = some sa := by
  simp [ueOnCreateChild, h]

/-- A request with USE_TRANSPORT_MODE is answered without it: the response carries no
transport mode notification whatever the request. -/
@[req "REQ-24502-7.5.5-001"]
def responseUsesTransportMode (_ : CreateChildRequest) (_ : CreateResponse) : Bool := false

/-- Gateway reaction to a rejected child SA. -/
inductive GwChoice where
  | stopAndReportFailure
  | continueWithOthers
  deriving DecidableEq, Repr

/-- With a single user plane SA the gateway stops and reports the failure of the PDU
session; with several it may continue with the others. -/
@[req "REQ-24502-7.5.4-004" "REQ-24502-7.5.4-005"]
def gatewayOnReject (singleSa continueAllowed : Bool) : GwChoice :=
  if singleSa then .stopAndReportFailure
  else if continueAllowed then .continueWithOthers else .stopAndReportFailure

theorem single_sa_stops (c : Bool) : gatewayOnReject true c = .stopAndReportFailure := rfl

/-- For an MPS priority UE the gateway may retry without the Additional QoS Information. -/
@[req "REQ-24502-7.5.4-006" "REQ-24502-7.6.2-002"]
def retryWithoutAdditionalQos (mps : Bool) (q : QosInfo) : Option QosInfo :=
  if mps then some { q with additional := none } else none

/-! ## Child SA modification (7.6) -/

/-- The gateway may modify a child SA with an INFORMATIONAL request carrying UP_SA_INFO
(identifying the SA) and 5G_QOS_INFO. -/
structure ModifyRequest where
  upSaInfoSpi : Nat
  qosInfo : QosInfo
  deriving DecidableEq, Repr

@[req "REQ-24502-7.6.1-001" "REQ-24502-7.6.2-001"]
def modifyRequest (s : Sender) (spi : Nat) (q : QosInfo) : Option ModifyRequest :=
  match s with
  | .gateway => some ⟨spi, q⟩
  | .ue => none

/-- The UE may accept or reject the modification. -/
@[req "REQ-24502-7.6.1-002"]
inductive ModifyResponse where
  /-- An empty INFORMATIONAL response. -/
  | acknowledge
  | reject (reason : Nat)
  deriving DecidableEq, Repr

def applyQos (q : QosInfo) (c : ChildSa) : ChildSa :=
  { c with pduSessionId := q.pduSessionId.toNat, qfis := q.qfis, dscp := q.dscp,
           isDefault := q.isDefault }

/-- On accept: empty response and local update; otherwise the reason is sent and nothing
changes. A failed reservation is NO_RESOURCES_OVER_N3GPP. -/
@[req "REQ-24502-7.6.3-001" "REQ-24502-7.6.3-002" "REQ-24502-7.6.3-003" "REQ-24502-7.6.3-004"]
def ueOnModify (acceptable : Bool) (rsv : Reservation) (reason : Nat) (sa : IkeSa)
    (m : ModifyRequest) : IkeSa × ModifyResponse :=
  if rsv = .failed ∧ m.qosInfo.additional.isSome then (sa, .reject noResourcesOverN3gppType)
  else if acceptable then
    ({ sa with children := sa.children.map fun c =>
        if c.ueSpi = m.upSaInfoSpi then applyQos m.qosInfo c else c }, .acknowledge)
  else (sa, .reject reason)

@[req "REQ-24502-7.6.3-005" "REQ-24502-7.6.3-006" "REQ-24502-7.6.3-007" "REQ-24502-7.6.3-008"]
theorem rejected_modification_unchanged (rsv : Reservation) (reason : Nat) (sa : IkeSa)
    (m : ModifyRequest) (h : (ueOnModify false rsv reason sa m).2 ≠ .acknowledge) :
    (ueOnModify false rsv reason sa m).1 = sa := by
  unfold ueOnModify
  split <;> simp

/-! ## Child SA deletion (7.7) -/

/-- Either end may release the child SAs of a PDU session. -/
@[req "REQ-24502-7.7.1-001"]
def childDeletionInitiators : List Sender := [.ue, .gateway]

/-- The Delete payload: Protocol ID 3 (ESP) and all the initiator's ESP SPIs of the
released PDU session. -/
@[req "REQ-24502-7.7.2.1-001" "REQ-24502-7.7.2.1-002" "REQ-24502-7.7.2.1-003" "REQ-24502-7.7.2.1-004"]
def childDeletePayload (s : Sender) (pdu : Nat) (sa : IkeSa) : DeletePayload :=
  ⟨3, (sa.children.filter (·.pduSessionId == pdu)).map fun c =>
    match s with | .ue => c.ueSpi | .gateway => c.gwSpi⟩

/-- The same payload for a UE initiated deletion. -/
@[req "REQ-24502-7.7.3.1-001" "REQ-24502-7.7.3.1-002" "REQ-24502-7.7.3.1-003" "REQ-24502-7.7.3.1-004"]
def ueChildDeletePayload (pdu : Nat) (sa : IkeSa) : DeletePayload := childDeletePayload .ue pdu sa

theorem childDelete_covers (s : Sender) (pdu : Nat) (sa : IkeSa) :
    (childDeletePayload s pdu sa).protocolId = 3 ∧
      (childDeletePayload s pdu sa).spis.length =
        (sa.children.filter (·.pduSessionId == pdu)).length := by
  simp [childDeletePayload]

/-- The response returns the Delete payload, without error Notify, and both ends remove the
session's child SAs. -/
@[req "REQ-24502-7.7.2.2-001" "REQ-24502-7.7.2.2-002" "REQ-24502-7.7.3.2-001" "REQ-24502-7.7.3.2-002"]
def onChildDeleteRequest (pdu : Nat) (sa : IkeSa) (d : DeletePayload) : IkeSa × DeletePayload :=
  ({ sa with children := sa.children.filter (·.pduSessionId != pdu) }, d)

theorem childDelete_removes (pdu : Nat) (sa : IkeSa) (d : DeletePayload) :
    ∀ c ∈ (onChildDeleteRequest pdu sa d).1.children, c.pduSessionId ≠ pdu := by
  intro c hc
  simp [onChildDeleteRequest, List.mem_filter] at hc
  exact hc.2

/-- No response to a child deletion: the whole IKE SA is discarded. -/
@[req "REQ-24502-7.7.2.3-001" "REQ-24502-7.7.2.3-002" "REQ-24502-7.7.3.3-001" "REQ-24502-7.7.3.3-002"]
def onChildDeleteTimeout (initiatorSide : Sender) (p : Peer) := discard initiatorSide p

/-! ## Liveness checks (7.8, 7.9) -/

/-- The timeout the UE uses: the received attribute if the UE supports it and it was in the
CFG_REPLY, otherwise the pre-configured value. -/
@[req "REQ-24502-7.8.2-001" "REQ-24502-7.8.2-002"]
def livenessTimeout (supported : Bool) (received : Option Nat) (preconfigured : Nat) : Nat :=
  match supported, received with
  | true, some t => t
  | _, _ => preconfigured

theorem unsupported_uses_preconfigured (r : Option Nat) (p : Nat) :
    livenessTimeout false r p = p := rfl

/-- A liveness check is sent (INFORMATIONAL request without payloads) when nothing protected
arrived for the whole timeout period; the gateway's period follows local policy. -/
@[req "REQ-24502-7.8.2-003" "REQ-24502-7.9.2-001"]
def livenessDue (now lastProtected period : Nat) : Bool := decide (lastProtected + period ≤ now)

theorem recent_traffic_no_check (now p : Nat) (h : 0 < p) : livenessDue now now p = false := by
  simp [livenessDue]; omega

/-- The responder answers with an INFORMATIONAL response. -/
@[req "REQ-24502-7.8.3-001" "REQ-24502-7.9.3-001"]
def onLivenessRequest (p : Peer) : Peer × Bool := (p, p.isSome)

/-- With a response the check succeeded; without one the IKE SA has failed, all its states
are discarded and the release is indicated. -/
@[req "REQ-24502-7.8.3-002" "REQ-24502-7.8.4-001" "REQ-24502-7.8.4-002" "REQ-24502-7.8.4-003"]
def onLivenessResult (responded : Bool) (p : Peer) : Peer × List Indication :=
  if responded then (p, []) else discard .ue p

@[req "REQ-24502-7.9.3-002" "REQ-24502-7.9.4-001" "REQ-24502-7.9.4-002" "REQ-24502-7.9.4-003"]
def onGatewayLivenessResult (responded : Bool) (p : Peer) : Peer × List Indication :=
  if responded then (p, []) else discard .gateway p

/-! ## Rekeying (7.10, 7.11) -/

/-- Rekeying is optional; when all ends support it, SAs are rekeyed proactively, each end
enforcing its own expiry policy. -/
@[req "REQ-24502-7.10.1-001" "REQ-24502-7.10.1-002" "REQ-24502-7.11.1-001" "REQ-24502-7.11.1-002"]
def mustRekey (ueSupports gwSupports : Bool) (age policyLimit : Nat) : Bool :=
  ueSupports && gwSupports && decide (policyLimit ≤ age)

/-- While the new SA is being established the old one stays for incoming data; it is deleted
once the new one is established. -/
structure Rekey (α : Type) where
  old : α
  new : Option α
  deriving Repr

def Rekey.inbound {α : Type} (r : Rekey α) : List α := r.old :: r.new.toList

/-- Once the new SA is established, only it remains. -/
@[req "REQ-24502-7.10.1-003" "REQ-24502-7.10.1-004" "REQ-24502-7.11.1-003" "REQ-24502-7.11.1-004"]
def Rekey.complete {α : Type} (r : Rekey α) : α := r.new.getD r.old

theorem old_kept_while_pending {α : Type} (old new : α) :
    old ∈ (Rekey.inbound ⟨old, some new⟩) := by
  simp [Rekey.inbound]

/-- The CREATE_CHILD_SA request with REKEY_SA: the initiator's IKE SPI, or Protocol ID 3 and
the initiator's ESP SPI. -/
structure RekeyRequest where
  protocolId : Nat
  spi : Nat
  deriving DecidableEq, Repr

@[req "REQ-24502-7.10.2.1-001" "REQ-24502-7.10.3.1-001"]
def ikeRekeyRequest (s : Sender) (sa : IkeSa) : RekeyRequest :=
  ⟨1, match s with | .ue => sa.ueSpi | .gateway => sa.gwSpi⟩

@[req "REQ-24502-7.11.2.1-001" "REQ-24502-7.11.3.1-001"]
def ipsecRekeyRequest (s : Sender) (c : ChildSa) : RekeyRequest :=
  ⟨3, match s with | .ue => c.ueSpi | .gateway => c.gwSpi⟩

/-- On an accepted IKE SA rekey both SPIs become those of the CREATE_CHILD_SA exchange; the
response carries no error. -/
@[req "REQ-24502-7.10.2.2-001" "REQ-24502-7.10.2.2-002" "REQ-24502-7.10.2.2-003" "REQ-24502-7.10.3.2-001"]
def completeIkeRekey (sa : IkeSa) (newUe newGw : Nat) : IkeSa :=
  { sa with ueSpi := newUe, gwSpi := newGw }

@[req "REQ-24502-7.11.2.2-001" "REQ-24502-7.11.3.2-001" "REQ-24502-7.11.3.2-002" "REQ-24502-7.11.3.2-003"]
def completeIpsecRekey (c : ChildSa) (newUe newGw : Nat) : ChildSa :=
  { c with ueSpi := newUe, gwSpi := newGw }

@[req "REQ-24502-7.11.3.2-004"]
theorem rekey_keeps_binding (c : ChildSa) (u g : Nat) :
    (completeIpsecRekey c u g).pduSessionId = c.pduSessionId ∧
      (completeIpsecRekey c u g).qfis = c.qfis ∧ (completeIpsecRekey c u g).ueSpi = u ∧
      (completeIpsecRekey c u g).gwSpi = g := ⟨rfl, rfl, rfl, rfl⟩

/-- The outcome of a rekey request at its initiator. -/
inductive RekeyOutcome where
  | accepted | errorResponse | noResponse
  deriving DecidableEq, Repr

/-- IKE SA rekeying failures: an error deletes the IKE SA (by the deletion procedure), no
response discards it and indicates the release. -/
@[req "REQ-24502-7.10.2.3-001" "REQ-24502-7.10.2.3-002" "REQ-24502-7.10.2.3-003" "REQ-24502-7.10.3.3-001"]
def onIkeRekeyOutcome (s : Sender) (o : RekeyOutcome) (p : Peer) :
    Peer × List Indication × Option DeletePayload :=
  match o with
  | .accepted => (p, [], none)
  | .errorResponse => (none, (discard s p).2, initiateIkeDeletion s p)
  | .noResponse => ((discard s p).1, (discard s p).2, none)

@[req "REQ-24502-7.10.3.3-002" "REQ-24502-7.10.3.3-003"]
theorem rekey_no_response_discards (s : Sender) (p : Peer) :
    (onIkeRekeyOutcome s .noResponse p).1 = none := by
  simp [onIkeRekeyOutcome, discard_no_sa]

/-- IPsec SA rekeying failures: an error response deletes that IPsec SA, and the whole IKE SA
when it is the signalling SA. -/
@[req "REQ-24502-7.11.2.3-001" "REQ-24502-7.11.2.3-002" "REQ-24502-7.11.3.3-001" "REQ-24502-7.11.3.3-002"]
def onIpsecRekeyError (s : Sender) (sa : IkeSa) (c : ChildSa) : Peer × List Indication :=
  if c.isSignalling then discard s (some sa)
  else (some { sa with children := sa.children.erase c }, [])

/-- No response: all states of the IKE SA are discarded and the release indicated. -/
@[req "REQ-24502-7.11.2.3-003" "REQ-24502-7.11.2.3-004" "REQ-24502-7.11.3.3-003" "REQ-24502-7.11.3.3-004"]
def onIpsecRekeyTimeout (s : Sender) (p : Peer) := discard s p

theorem signalling_rekey_error_closes (s : Sender) (sa : IkeSa) (c : ChildSa)
    (h : c.isSignalling = true) : (onIpsecRekeyError s sa c).1 = none := by
  simp [onIpsecRekeyError, h, discard]

end FiveGLean.TS24502.Maintenance
