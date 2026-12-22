/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS26114.Sdp

/-!
# TS 26.114 clauses 7.1, 7.2 and 7.3.1 to 7.3.3: transport, RTCP and feedback
-/

namespace FiveGLean.TS26114

open FiveGLean.Spec

/-! ## Transport (clauses 7.1 and 7.2) -/

inductive MediaTransport where
  | rtpUdp | udp | tcp
  deriving DecidableEq, Repr

/-- Speech, video and real-time text use RTP over UDP on an IP interface; non-real-time media
may use UDP or TCP. -/
@[req "REQ-26114-7.1-001" "REQ-26114-7.1-002" "REQ-26114-7.2-001"]
def transportAllowed (realTime : Bool) (t : MediaTransport) : Bool :=
  t == .rtpUdp || !realTime

/-- The profiles to support: AVP for every media, AVPF mandatory for video and recommended for
the others. -/
@[req "REQ-26114-7.2-002" "REQ-26114-7.2-003" "REQ-26114-7.2-004" "REQ-26114-7.2-005"]
def mandatoryProfiles (kind : MediaKind) : List RtpProfile :=
  if kind = .video then [.avp, .avpf] else [.avp]

/-- The local ports of one RTP stream. -/
structure PortUse where
  sendRtp : Nat
  recvRtp : Nat
  sendRtcp : Nat
  recvRtcp : Nat
  deriving DecidableEq, Repr

/-- Symmetric RTP and RTCP: one port for both directions. -/
@[req "REQ-26114-7.2-006" "REQ-26114-7.3.1-002"]
def symmetricPorts (p : PortUse) : Bool := p.sendRtp == p.recvRtp && p.sendRtcp == p.recvRtcp

/-- A packet is accepted whatever its source port is, even if it is not the port we send to. -/
@[req "REQ-26114-7.2-007" "REQ-26114-7.3.1-003"]
def acceptFromPort (_sentTo _source : Nat) : Bool := true

/-! ## RTCP bandwidth and deactivation (clause 7.3.1) -/

/-- The `b=RS` and `b=RR` of one side. -/
structure RtcpBw where
  rs : Nat
  rr : Nat
  deriving DecidableEq, Repr

/-- An MTSI client has an RTCP implementation, always writes both modifiers, understands
them, and bounds the total bandwidth. -/
@[req "REQ-26114-7.3.1-001" "REQ-26114-7.3.1-004" "REQ-26114-7.3.1-005"
  "REQ-26114-7.3.1-006"]
def rtcpSdpValid (rs rr : Option Nat) (limit : Nat) : Bool :=
  rs.isSome && rr.isSome && decide (rs.getD 0 + rr.getD 0 ≤ limit)

/-- The session values are those of the answer. -/
@[req "REQ-26114-7.3.1-007"]
def negotiatedRtcpBw (_offer answer : RtcpBw) : RtcpBw := answer

/-- RTCP may be deactivated only on a point-to-point speech-only session. -/
@[req "REQ-26114-7.3.1-008" "REQ-26114-7.3.1-012" "REQ-26114-7.3.1-010"]
def rtcpOffAllowed (pointToPoint speechOnly : Bool) : Bool := pointToPoint && speechOnly

/-- A peer that asks for zero gets zero back. -/
@[req "REQ-26114-7.3.1-009"]
def answerRtcpBw (offer own : RtcpBw) : RtcpBw :=
  if offer.rs = 0 ∧ offer.rr = 0 then ⟨0, 0⟩ else own

/-- Events that make a speech-only client re-negotiate its RTCP bandwidth. -/
inductive RtcpEvent where
  | hold | resume
  /-- Another synchronized RTP stream or transport feedback is needed. -/
  | needSync
  deriving DecidableEq, Repr

/-- `RR > 0` is offered for hold and for synchronization, zero again on resume when RTCP had
been turned off; elsewhere `RR` stays positive. -/
@[req "REQ-26114-7.3.1-011" "REQ-26114-7.3.1-013" "REQ-26114-7.3.1-014"
  "REQ-26114-7.3.1-015"]
def rrAfter (wasOff : Bool) (configuredRr : Nat) : RtcpEvent → Nat
  | .hold | .needSync => max configuredRr 1
  | .resume => if wasOff then 0 else max configuredRr 1

theorem rrAfter_hold_positive (off : Bool) (rr : Nat) : 0 < rrAfter off rr .hold := by
  simp only [rrAfter]; omega

/-! ## Speech feedback (clause 7.3.2) -/

/-- AVPF should be supported for speech; `trr-int` is zero or absent without reduced-size
RTCP. -/
@[req "REQ-26114-7.3.2-001" "REQ-26114-7.3.2-002"]
def trrIntValid (reducedSize : Bool) (trrInt : Option Nat) : Bool :=
  reducedSize || trrInt.all (· == 0)

/-- RTCP packet size limits: a compound packet at most 4 times the size of the RTP packets of
the highest speech mode, reduced-size and semi-compound at most 2 times; both should be at most
1 time. -/
@[req "REQ-26114-7.3.2-003" "REQ-26114-7.3.2-004"]
def rtcpSizeValid (compound : Bool) (rtcpOctets rtpOctets : Nat) : Bool :=
  decide (rtcpOctets ≤ (if compound then 4 else 2) * rtpOctets)

/-- ECN feedback support: the AVPF ECN message implies the XR summary report. -/
@[req "REQ-26114-7.3.2-005" "REQ-26114-7.3.2-006" "REQ-26114-7.3.3-009"
  "REQ-26114-7.3.3-010"]
def ecnReportSupportValid (avpfEcn xrSummary : Bool) : Bool := !avpfEcn || xrSummary

/-- Which adaptation inputs a client acts on. -/
structure AdaptationInputs where
  appRequest : Bool
  ecnFeedback : Bool
  xrSummary : Bool
  anbr : Option Nat
  deriving DecidableEq, Repr

inductive AdaptationSource where
  | appRequest | ecnFeedback | xrSummary | anbr | nothing
  deriving DecidableEq, Repr

/-- Application requests win over RTCP ECN feedback, which wins over XR summaries (and no
further adaptation follows a recent application request). ANBR is used when available. -/
@[req "REQ-26114-7.3.2-008" "REQ-26114-7.3.2-009" "REQ-26114-7.3.2-010"
  "REQ-26114-7.3.2-011"]
def adaptationSource (i : AdaptationInputs) : AdaptationSource :=
  if i.appRequest then .appRequest
  else if i.anbr.isSome then .anbr
  else if i.ecnFeedback then .ecnFeedback
  else if i.xrSummary then .xrSummary
  else .nothing

theorem no_xr_after_app (i : AdaptationInputs) (h : i.appRequest = true) :
    adaptationSource i ≠ .xrSummary := by simp [adaptationSource, h]

/-- What a client does on ECN-CE for speech: it asks for adaptation with a CMR (in the RTP
payload or RTCP-APP). -/
@[req "REQ-26114-7.3.2-007" "REQ-26114-7.3.2-012"]
def onEcnCeSpeech (ceMarked : Bool) : Bool := ceMarked

/-- The channel of a mode adaptation request. -/
inductive CmrChannel where
  | inband | rtcpApp
  deriving DecidableEq, Repr

/-- The situation of the requester. -/
structure CmrSituation where
  rtcpBandwidthZero : Bool
  appUnanswered : Bool
  appNegotiated : Bool
  evsPayloadCmrDisabled : Bool
  /-- Requests combined with other codec control requests (clause 10.2.1). -/
  withOtherRequests : Bool
  unidirectional : Bool
  featureTagReceived : Bool
  ecnTriggered : Bool
  avp : Bool
  deriving DecidableEq, Repr

/-- The channel of a mode request. Inband CMR is used when RTCP-APP cannot work; RTCP-APP is
used when the EVS payload CMR is disabled, for combined requests and for unidirectional
streams; without an MTSI feature tag, or with fast ECN adaptation on AVP, inband is used. -/
@[req "REQ-26114-7.3.2-013" "REQ-26114-7.3.2-014" "REQ-26114-7.3.2-015"
  "REQ-26114-7.3.2-016"]
def cmrChannel (s : CmrSituation) : CmrChannel :=
  if s.unidirectional || s.withOtherRequests ||
      (s.appNegotiated && s.evsPayloadCmrDisabled) then .rtcpApp
  else if s.rtcpBandwidthZero || s.appUnanswered || !s.appNegotiated ||
      !s.featureTagReceived || (s.ecnTriggered && s.avp) then .inband
  else .rtcpApp

@[req "REQ-26114-7.3.2-017" "REQ-26114-7.3.2-019" "REQ-26114-7.3.2-020"
  "REQ-26114-7.3.2-021"]
theorem cmr_inband_without_app (s : CmrSituation) (hu : s.unidirectional = false)
    (ho : s.withOtherRequests = false) (h : s.appNegotiated = false) :
    cmrChannel s = .inband := by
  simp [cmrChannel, hu, ho, h]

@[req "REQ-26114-7.3.2-018" "REQ-26114-7.3.2-022" "REQ-26114-7.3.2-023"]
theorem cmr_app_required (s : CmrSituation)
    (h : s.unidirectional = true ∨ s.withOtherRequests = true ∨
      (s.appNegotiated = true ∧ s.evsPayloadCmrDisabled = true)) : cmrChannel s = .rtcpApp := by
  rcases h with h | h | ⟨h1, h2⟩
  · simp [cmrChannel, h]
  · simp [cmrChannel, h]
  · simp [cmrChannel, h1, h2]

/-! ## Video feedback (clause 7.3.3) -/

/-- The feedback a video client implements. -/
structure VideoFeedbackSupport where
  avpf : Bool
  nack : Bool
  pli : Bool
  tmmbr : Bool
  fir : Bool
  sipInfoPictureUpdate : Bool
  deriving DecidableEq, Repr

/-- AVPF, NACK, PLI, TMMBR/TMMBN and FIR are mandatory; SIP INFO picture update is not
used. -/
@[req "REQ-26114-7.3.3-001" "REQ-26114-7.3.3-002" "REQ-26114-7.3.3-003"
  "REQ-26114-7.3.3-004"]
def videoFeedbackValid (s : VideoFeedbackSupport) : Bool :=
  s.avpf && s.nack && s.pli && s.tmmbr && s.fir && !s.sipInfoPictureUpdate

@[req "REQ-26114-7.3.3-005" "REQ-26114-7.3.3-007"]
theorem videoFeedback_fir (s : VideoFeedbackSupport) (h : videoFeedbackValid s = true) :
    s.fir = true ∧ s.sipInfoPictureUpdate = false := by
  simp only [videoFeedbackValid, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.2, h.2⟩

/-- A FIR within the response wait time after the previous one is ignored. -/
@[req "REQ-26114-7.3.3-006"]
def handleFir (lastResponseMs : Option Nat) (rwtMs nowMs : Nat) : Bool :=
  lastResponseMs.all fun t => decide (t + rwtMs ≤ nowMs)

/-- Only negotiated feedback messages are used. -/
@[req "REQ-26114-7.3.3-008"]
def usableFeedback {α : Type} [BEq α] (negotiated wanted : List α) : List α :=
  wanted.filter negotiated.contains

theorem usableFeedback_negotiated {α : Type} [BEq α] [LawfulBEq α] (n w : List α) (x : α)
    (h : x ∈ usableFeedback n w) : x ∈ n := by
  simp only [usableFeedback, List.mem_filter] at h
  exact List.contains_iff_mem.mp h.2

/-- With ECN and TMMBR, ECN-CE triggers TMMBR and no AVPF ECN feedback. -/
inductive VideoEcnReaction where
  | tmmbr | avpfEcn | none_
  deriving DecidableEq, Repr

@[req "REQ-26114-7.3.3-011"]
def onEcnCeVideo (tmmbr avpfEcn : Bool) : VideoEcnReaction :=
  if tmmbr then .tmmbr else if avpfEcn then .avpfEcn else .none_

/-- The same precedence as for speech applies to video, with TMMBR as application request. -/
@[req "REQ-26114-7.3.3-012" "REQ-26114-7.3.3-013" "REQ-26114-7.3.3-014"
  "REQ-26114-7.3.3-015"]
def videoAdaptationSource (i : AdaptationInputs) : AdaptationSource := adaptationSource i

/-- A receiving client may send TMMBR/TMMBN according to its adaptation decisions. -/
@[req "REQ-26114-7.3.3-016"]
def mayRequestRate (adaptationWants : Option Nat) : Bool := adaptationWants.isSome

end FiveGLean.TS26114
