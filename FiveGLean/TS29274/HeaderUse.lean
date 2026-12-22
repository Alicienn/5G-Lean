/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.Header
import FiveGLean.TS29274.Cause
import FiveGLean.TS29274.Transport

/-!
# Use of the header (clause 5.5) and fallback to GTPv1 (clause 7.10)

Which messages carry TEID 0, the "P" and "T" flags of EPC specific messages,
and the decision to fall back from GTPv2 to GTPv1. What a node knows (whether
it holds the peer's TEID, whether ISR is active) is an input.
-/

namespace FiveGLean.TS29274.HeaderUse

open FiveGLean.Spec FiveGLean.TS29274 FiveGLean.TS29274.Transport

/-! ## TEID 0 (clause 5.5.2) -/

/-- Messages named by clause 5.5.2. -/
inductive Msg where
  | createSessionRequest | createIndirectTunnelRequest | identification
  | forwardRelocationRequest | contextRequest | relocationCancelRequest
  | relocationCancelResponse | deletePdnConnectionSet | configurationTransferTunnel
  | ranInformationRelay | mbmsSessionStartRequest | pgwRestartNotification
  | downlinkDataNotification | stopPagingIndication | suspend
  | pgwDownlinkTriggeringNotification | pgwDownlinkTriggeringAck | ueRegistrationQuery
  | other
  deriving DecidableEq, Repr

/-- What the sender knows. -/
structure Ctx where
  iface : Interface
  /-- The sender holds the peer's control plane TEID. -/
  peerTeidKnown : Bool := false
  /-- The SGW for indirect data forwarding is not the anchor SGW. -/
  forwardingSgwDiffers : Bool := false
  isrActive : Bool := false
  allocatesNewS3Teid : Bool := false
  /-- The request this message answers carried the Sender F-TEID. -/
  senderFteidReceived : Bool := true
  /-- Network triggered service restoration procedure of TS 23.007. -/
  restoration : Bool := false
  deriving DecidableEq, Repr

/-- Messages that always carry TEID 0: they concern no tunnel endpoint of the
peer. -/
@[req "REQ-29274-5.5.2-005" "REQ-29274-5.5.2-011" "REQ-29274-5.5.2-012"
  "REQ-29274-5.5.2-013"]
def alwaysNoTeid : Msg → Bool
  | .identification | .deletePdnConnectionSet | .configurationTransferTunnel
  | .ranInformationRelay => true
  | _ => false

/-- The second group of messages that always carry TEID 0. -/
@[req "REQ-29274-5.5.2-019" "REQ-29274-5.5.2-020" "REQ-29274-5.5.2-025"]
def alwaysNoTeid₂ : Msg → Bool
  | .mbmsSessionStartRequest | .pgwRestartNotification | .ueRegistrationQuery => true
  | _ => false

/-- Session and tunnel creation: TEID 0 until the peer's TEID is known. -/
@[req "REQ-29274-5.5.2-002" "REQ-29274-5.5.2-003" "REQ-29274-5.5.2-004"]
def noTeidAtCreation (m : Msg) (c : Ctx) : Bool :=
  match m with
  | .createSessionRequest =>
    match c.iface with
    | .s2a | .s2b | .s5 | .s8 => true
    | .s4 | .s11 => !c.peerTeidKnown
    | _ => false
  | .createIndirectTunnelRequest => (c.iface == .s4 || c.iface == .s11) && c.forwardingSgwDiffers
  | _ => false

/-- Relocation and context transfer between core nodes. -/
@[req "REQ-29274-5.5.2-006" "REQ-29274-5.5.2-007" "REQ-29274-5.5.2-008"
  "REQ-29274-5.5.2-009"]
def noTeidAtRelocation (m : Msg) (c : Ctx) : Bool :=
  match m with
  | .forwardRelocationRequest =>
    match c.iface with
    | .s10 | .s16 | .n26 => true
    | .s3 => !c.isrActive || c.allocatesNewS3Teid
    | _ => false
  | .contextRequest => c.iface == .s10 || c.iface == .s16 || c.iface == .s3 || c.iface == .n26
  | .relocationCancelRequest => !c.peerTeidKnown
  | _ => false

/-- Responses and restoration messages whose sender does not hold the TEID. -/
@[req "REQ-29274-5.5.2-010" "REQ-29274-5.5.2-021" "REQ-29274-5.5.2-022"
  "REQ-29274-5.5.2-024"]
def noTeidAtRestoration (m : Msg) (c : Ctx) : Bool :=
  match m with
  | .relocationCancelResponse => !c.peerTeidKnown
  | .downlinkDataNotification => c.restoration && !c.senderFteidReceived
  | .stopPagingIndication => c.restoration && c.isrActive
  | .pgwDownlinkTriggeringNotification => true
  | .pgwDownlinkTriggeringAck => !c.senderFteidReceived
  | _ => false

/-- Suspension: S16, or S3 without ISR. -/
@[req "REQ-29274-5.5.2-023"]
def noTeidAtSuspend (m : Msg) (c : Ctx) : Bool :=
  m == .suspend && (c.iface == .s16 || (c.iface == .s3 && !c.isrActive))

/-- The TEID field is present and 0 for this message in this state. -/
@[req "REQ-29274-5.5.2-001" "REQ-29274-5.5.1-025"]
def teidIsZero (m : Msg) (c : Ctx) : Bool :=
  alwaysNoTeid m || alwaysNoTeid₂ m || noTeidAtCreation m c || noTeidAtRelocation m c ||
    noTeidAtRestoration m c || noTeidAtSuspend m c

theorem createSession_s5_zero (c : Ctx) (h : c.iface = .s5) :
    teidIsZero .createSessionRequest c = true := by
  simp [teidIsZero, noTeidAtCreation, h]

theorem other_never_zero (c : Ctx) : teidIsZero .other c = false := by
  simp [teidIsZero, alwaysNoTeid, alwaysNoTeid₂, noTeidAtCreation, noTeidAtRelocation,
    noTeidAtRestoration, noTeidAtSuspend]

/-! ## Rejecting a message with an unknown or erroneous TEID -/

/-- TEID and cause of the rejection of a request. `peer` is the peer's TEID when
the node has looked it up. -/
structure Rejection where
  teid : Nat
  cause : Nat
  deriving DecidableEq, Repr

/-- An unknown TEID is answered "Context not found" with TEID 0. -/
@[req "REQ-29274-5.5.2-014"]
def rejectUnknownTeid : Rejection := { teid := 0, cause := CauseValue.contextNotFound }

/-- A protocol error is rejected with the peer's TEID if looked up, else 0, and
then never with "Context not found". -/
@[req "REQ-29274-5.5.2-015" "REQ-29274-5.5.2-016" "REQ-29274-5.5.2-017"
  "REQ-29274-5.5.2-018"]
def rejectProtocolError (peer : Option Nat) (cause : Nat) : Rejection :=
  match peer with
  | some t => { teid := t, cause }
  | none =>
    { teid := 0,
      cause := if cause = CauseValue.contextNotFound then CauseValue.requestRejected else cause }

theorem rejectProtocolError_none_not_context_not_found (cause : Nat) :
    (rejectProtocolError none cause).cause ≠ CauseValue.contextNotFound := by
  simp only [rejectProtocolError]
  split
  · decide
  · assumption

/-! ## The "P" and "T" flags (clause 5.5.1) -/

/-- The message types that may carry the "P" flag: Create Session Response (33)
and Create Bearer Response (96). -/
@[req "REQ-29274-5.5.1-011" "REQ-29274-5.5.1-004"]
def mayPiggyback (msgType : Nat) : Bool := msgType == 33 || msgType == 96

/-- A piggybacked initial message follows the response: one Create Bearer
Request (95) after the Create Session Response, one Modify Bearer Request (34)
after the Create Bearer Response. -/
@[req "REQ-29274-5.5.1-008" "REQ-29274-5.5.1-009"]
def piggybackedType (msgType : Nat) : Option Nat :=
  if msgType = 33 then some 95 else if msgType = 96 then some 34 else none

/-- A Create Bearer Response may set "P" only if the Create Session Response of
the procedure had it set. -/
@[req "REQ-29274-5.5.1-010"]
def createBearerResponseP (sessionResponseHadP wantsP : Bool) : Bool :=
  wantsP && sessionResponseHadP

theorem createBearerResponseP_needs (a b : Bool) (h : createBearerResponseP a b = true) :
    a = true := by
  cases a <;> simp_all [createBearerResponseP]

/-- The "T" flag is set in every EPC specific message: all but Echo Request (1),
Echo Response (2) and Version Not Supported Indication (3). -/
@[req "REQ-29274-5.5.1-001" "REQ-29274-5.5.1-014" "REQ-29274-5.5.1-019"
  "REQ-29274-5.5.1-024"]
def teidFlag (msgType : Nat) : Bool := !(msgType == 1 || msgType == 2 || msgType == 3)

/-- Spare bits are sent as 0 and ignored on receipt. -/
@[req "REQ-29274-5.5.1-017"]
def spareOk (received : Nat) : Bool := received < 16

/-- The message priority sits in bits 8 to 5 of octet 12 when "MP" is set. -/
@[req "REQ-29274-5.5.1-018" "REQ-29274-5.5.1-026"]
def priorityOctet (mp : Bool) (priority : Nat) : Nat := if mp then priority % 16 * 16 else 0

theorem priorityOctet_recovers (p : Nat) (h : p < 16) : priorityOctet true p / 16 = p := by
  simp [priorityOctet, Nat.mod_eq_of_lt h]

/-! ## Fallback to GTPv1 (clause 7.10) -/

/-- What a peer has answered. -/
inductive PeerAnswer where
  /-- A GTPv1 "Version Not Supported" message. -/
  | versionNotSupportedV1
  /-- A GTPv2 message with cause "Fallback to GTPv1". -/
  | causeFallback
  | other
  deriving DecidableEq, Repr

/-- Version used towards a node before any tunnel exists: GTPv2. -/
@[req "REQ-29274-7.10-001" "REQ-29274-7.10-002"]
def initialVersion : Nat := version

/-- During an inter-SGSN handover the source sends GTPv1 when the PDP contexts
were established to GGSNs, or when there is none and a node does not support
GTPv2 for it. -/
@[req "REQ-29274-7.10-003"]
def interSgsnHandoverVersion (contextsToGgsn noActiveContext bothSupportV2 : Bool) : Nat :=
  if contextsToGgsn || (noActiveContext && !bothSupportV2) then 1 else 2

/-- Fallback happens only on these answers. -/
@[req "REQ-29274-7.10-004" "REQ-29274-7.10-005" "REQ-29274-7.10-006"]
def mayFallback : PeerAnswer → Bool
  | .versionNotSupportedV1 | .causeFallback => true
  | .other => false

/-- The old S4 SGSN answers with "Fallback to GTPv1" for a UE whose PDP context
goes to a GGSN: it shall over S16, it may over S3. -/
@[req "REQ-29274-7.10-007" "REQ-29274-7.10-008" "REQ-29274-7.10-011"
  "REQ-29274-7.10-012"]
def oldSgsnMustSendFallback (iface : Interface) (contextToGgsn : Bool) : Bool :=
  contextToGgsn && iface == .s16

/-- On receipt the new node aborts the GTPv2 procedure and sends a GTPv1 SGSN
Context Request; the fallback is for this UE and procedure only. -/
@[req "REQ-29274-7.10-009" "REQ-29274-7.10-013"]
def onFallbackCause (v2Procedures : List Nat) (ue : Nat) : List Nat × Nat :=
  (v2Procedures.filter (· != ue), ue)

/-- Other UEs' procedures stay on GTPv2. -/
@[req "REQ-29274-7.10-010" "REQ-29274-7.10-014"]
theorem onFallbackCause_others (ps : List Nat) (ue other : Nat) (h : other ∈ ps) (hn : other ≠ ue) :
    other ∈ (onFallbackCause ps ue).1 := by
  simp [onFallbackCause, List.mem_filter, h, hn]

/-- An established tunnel keeps its version unless a peer node changes. -/
@[req "REQ-29274-7.10-015"]
def tunnelVersion (current : Nat) (peerChanged : Bool) (proposed : Nat) : Nat :=
  if peerChanged then proposed else current

theorem tunnelVersion_stable (c p : Nat) : tunnelVersion c false p = c := rfl

#guard teidIsZero .forwardRelocationRequest { iface := .s3, isrActive := true } = false
#guard teidIsZero .createSessionRequest { iface := .s11, peerTeidKnown := true } = false
#guard interSgsnHandoverVersion false true false = 1

end FiveGLean.TS29274.HeaderUse
