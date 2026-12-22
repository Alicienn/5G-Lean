/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS26114.Sdp

/-!
# TS 26.114 clauses 6.1, 6.2.1 and 6.2.2.1: session setup, RTP profiles and speech ECN

The offerer and the answerer are functions; SIP responses are the input of the retry rule.
-/

namespace FiveGLean.TS26114

open FiveGLean.Spec

/-! ## General tools (clause 6.1) -/

/-- Access technologies relevant to ECN triggered adaptation. -/
inductive Access where
  | eutran | utraHspa | other
  deriving DecidableEq, Repr

/-- ECN triggered rate adaptation may be negotiated if the client adapts at several bit rates,
the session allows it and the access is E-UTRAN or UTRA/HSPA. ECN and OMA-DM are options. -/
@[req "REQ-26114-6.1-001" "REQ-26114-6.1-002" "REQ-26114-6.1-003"]
def mayNegotiateEcn (adapts sessionAllows : Bool) (access : Access) : Bool :=
  adapts && sessionAllows && access != .other

/-! ## What the session setup determines (clause 6.2.1) -/

/-- The kinds of transport a media stream can use. -/
inductive StreamType where
  | rtp | udp | dataChannel
  deriving DecidableEq, Repr

/-- The parameters a session setup determines. -/
inductive Param where
  | ipAddress | rtpProfile | udpPort | codec | payloadType | payloadFormat
  | sctpPort | dtlsRole | dtlsId | fingerprint | ice | maxBandwidth
  deriving DecidableEq, Repr

@[req "REQ-26114-6.2.1-001" "REQ-26114-6.2.1-003" "REQ-26114-6.2.1-004"]
def mandatoryParams : StreamType → List Param
  | .rtp => [.ipAddress, .rtpProfile, .udpPort, .codec, .payloadType, .payloadFormat]
  | .udp => [.ipAddress, .udpPort]
  | .dataChannel => [.ipAddress, .udpPort, .sctpPort, .dtlsRole, .dtlsId, .fingerprint, .ice]

/-- With a non-zero port, the maximum session bandwidth is determined too. ECN usage, ICE
Lite and other parameters are optional. -/
@[req "REQ-26114-6.2.1-002" "REQ-26114-6.2.1-005" "REQ-26114-6.2.1-006"]
def requiredParams (t : StreamType) (port : Nat) : List Param :=
  mandatoryParams t ++
    (if port ≠ 0 ∧ t ≠ .udp then [.maxBandwidth] else [])

def setupComplete (t : StreamType) (port : Nat) (determined : List Param) : Bool :=
  (requiredParams t port).all determined.contains

/-! ## RTP profile negotiation (clause 6.2.1) -/

/-- What the offerer knows about the answerer's support of AVPF. -/
inductive Knowledge where
  | unknown
  /-- A preceding offer showed that AVPF is supported. -/
  | avpfSupported
  deriving DecidableEq, Repr

/-- The shape of an offer's profiles. -/
structure ProfileOffer where
  mLine : RtpProfile
  /-- Profiles offered with `a=pcfg`. -/
  pcfg : List RtpProfile := []
  deriving DecidableEq, Repr

def ProfileOffer.all (o : ProfileOffer) : List RtpProfile := o.mLine :: o.pcfg

/-- AVP on the `m=` line, AVPF as a potential configuration. -/
@[req "REQ-26114-6.2.1-016" "REQ-26114-6.2.1-020" "REQ-26114-6.2.1-022"]
def capNegOffer : ProfileOffer := { mLine := .avp, pcfg := [.avpf] }

/-- The offer for a media stream. `videoUsesCapNeg` is the free choice the text leaves for
video: AVPF with AVP through SDPCapNeg, or AVPF alone. -/
@[req "REQ-26114-6.2.1-011" "REQ-26114-6.2.1-017" "REQ-26114-6.2.1-019"]
def profileOffer (kind : MediaKind) (k : Knowledge) (videoUsesCapNeg : Bool) : ProfileOffer :=
  match k, kind with
  | .avpfSupported, _ => { mLine := .avpf }
  | .unknown, .video => if videoUsesCapNeg then capNegOffer else { mLine := .avpf }
  | .unknown, _ => capNegOffer

/-- Every offer contains at least one profile. -/
@[req "REQ-26114-6.2.1-007" "REQ-26114-6.2.1-008"]
theorem offer_has_profile (kind : MediaKind) (k : Knowledge) (c : Bool) :
    (profileOffer kind k c).all ≠ [] := by simp [ProfileOffer.all]

/-- The first offer of voice or text includes AVP on the `m=` line. -/
@[req "REQ-26114-6.2.1-009"]
theorem first_offer_voice_text_avp (kind : MediaKind) (c : Bool) (h : kind ≠ .video) :
    (profileOffer kind .unknown c).mLine = .avp := by
  cases kind <;> first | rfl | exact absurd rfl h

/-- The first offer of video includes AVPF. -/
@[req "REQ-26114-6.2.1-010"]
theorem first_offer_video_avpf (c : Bool) :
    RtpProfile.avpf ∈ (profileOffer .video .unknown c).all := by
  cases c <;> decide

/-- The capability of an answerer. -/
structure Answerer where
  avpf : Bool
  capNeg : Bool
  deriving DecidableEq, Repr

/-- The answer: the chosen profile, and whether SDPCapNeg attributes for AVPF are present. -/
structure ProfileAnswer where
  profile : RtpProfile
  capNegAvpfAttrs : Bool
  deriving DecidableEq, Repr

/-- AVPF is preferred and accepted whenever supported. An answerer without SDPCapNeg only
sees the `m=` line. Answering AVP carries no SDPCapNeg attribute for AVPF. `none` rejects the
media. -/
@[req "REQ-26114-6.2.1-012" "REQ-26114-6.2.1-021" "REQ-26114-6.2.1-023"
  "REQ-26114-6.2.1-024"]
def answerProfile (a : Answerer) (o : ProfileOffer) : Option ProfileAnswer :=
  if a.avpf && o.mLine == .avpf then some ⟨.avpf, false⟩
  else if a.avpf && a.capNeg && o.pcfg.contains .avpf then some ⟨.avpf, true⟩
  else if o.mLine == .avp then some ⟨.avp, false⟩
  else none

theorem answer_avp_no_capneg (a : Answerer) (o : ProfileOffer) (r : ProfileAnswer)
    (h : answerProfile a o = some r) (hp : r.profile = .avp) : r.capNegAvpfAttrs = false := by
  unfold answerProfile at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; cases hp
    · split at h
      · cases h; rfl
      · cases h

/-- A supporting answerer always ends up with AVPF when the offer makes it usable. -/
theorem answer_prefers_avpf (o : ProfileOffer) (h : RtpProfile.avpf ∈ o.all) :
    (answerProfile ⟨true, true⟩ o).map (·.profile) = some .avpf := by
  rcases o with ⟨m, p⟩
  cases m
  · have hm : RtpProfile.avpf ∈ p := by simpa [ProfileOffer.all] using h
    simp [answerProfile, hm]
  · simp [answerProfile]

/-- MTSI clients should support SDPCapNeg, and then the whole framework. -/
@[req "REQ-26114-6.2.1-013" "REQ-26114-6.2.1-014" "REQ-26114-6.2.1-015"]
def capNegSupportConforms (supports completeFramework supportsAvpf : Bool) : Bool :=
  (!supportsAvpf || supports) && (!supports || completeFramework)

/-- The outcome of an AVPF-only video offer. -/
inductive VideoOutcome where
  | accepted
  | mediaRejected
  /-- A 488 or 606 response whose SDP says that only AVP is supported for video. -/
  | failureAvpOnly (status : Nat)
  deriving DecidableEq, Repr

/-- A new offer with AVP should follow. -/
@[req "REQ-26114-6.2.1-018"]
def videoRetry : VideoOutcome → Option ProfileOffer
  | .accepted => none
  | .mediaRejected => some { mLine := .avp }
  | .failureAvpOnly s => if s = 488 ∨ s = 606 then some { mLine := .avp } else none

/-! ## Speech session parameters (clause 6.2.2.1) -/

/-- The speech parameters that the session setup of AMR, AMR-WB or EVS determines. -/
structure SpeechParams where
  codec : Codec
  profile : RtpProfile
  /-- Restricted AMR or AMR-WB mode set, if any. -/
  modeSet : Option (List Nat) := none
  bandwidthEfficient : Bool := true
  deriving DecidableEq, Repr

/-- Mode set restriction and payload format only exist for AMR and AMR-WB; EVS only needs
the RTP profile here. The other parameters default as far as the agreement allows. -/
@[req "REQ-26114-6.2.2.1-001" "REQ-26114-6.2.2.1-002" "REQ-26114-6.2.2.1-003"
  "REQ-26114-6.2.2.1-004"]
def speechParamsValid (p : SpeechParams) : Bool :=
  match p.codec with
  | .amr => p.modeSet.all (·.all (· < 8))
  | .amrWb => p.modeSet.all (·.all (· < 9))
  | .evs | .ivas => p.modeSet.isNone
  | _ => false

/-- What a speech offer proposes. -/
structure SpeechOffer where
  offersAvp : Bool
  offersAvpf : Bool
  rtcpApp : Bool
  /-- `b=RS` plus `b=RR`, in bit/s. -/
  rtcpBandwidth : Nat
  deriving DecidableEq, Repr

/-- AVP is always offered, AVPF should be and must be for RTCP-APP; AVPF needs RTCP
bandwidth. -/
@[req "REQ-26114-6.2.2.1-008" "REQ-26114-6.2.2.1-010" "REQ-26114-6.2.2.1-012"]
def speechOfferValid (o : SpeechOffer) : Bool :=
  o.offersAvp && (!o.rtcpApp || o.offersAvpf) && (!o.offersAvpf || 0 < o.rtcpBandwidth)

/-- The offer built by an MTSI client: AVP and AVPF, unless the caller's configuration
refuses AVPF and RTCP-APP is not used. RTCP-APP is offered when an EVS client needs it for
calls where the RTP-based CMR cannot be used. -/
@[req "REQ-26114-6.2.2.1-009" "REQ-26114-6.2.2.1-011" "REQ-26114-6.2.2.1-007"]
def buildSpeechOffer (wantAvpf needsRtcpAdaptation : Bool) (rtcpBw : Nat) : SpeechOffer :=
  let avpf := (wantAvpf || needsRtcpAdaptation) && 0 < rtcpBw
  { offersAvp := true, offersAvpf := avpf, rtcpApp := needsRtcpAdaptation && avpf,
    rtcpBandwidth := rtcpBw }

theorem buildSpeechOffer_valid (a b : Bool) (bw : Nat) :
    speechOfferValid (buildSpeechOffer a b bw) = true := by
  cases a <;> cases b <;> cases bw <;> simp [speechOfferValid, buildSpeechOffer]

/-- The SDP examples of annex A that an offer should follow: A.1 to A.3 for narrowband and
wideband, A.14 for EVS. -/
@[req "REQ-26114-6.2.2.1-005" "REQ-26114-6.2.2.1-006"]
def exampleClauses (offersEvs : Bool) : List String :=
  if offersEvs then ["A.14"] else ["A.1", "A.2", "A.3"]

/-! ## ECN for speech -/

/-- The `ecn-capable-rtp` attribute of an offer or answer. -/
structure EcnAttr where
  leapOfFaith : Bool
  ect0 : Bool
  /-- `a=rtcp-fb ... nack ecn`. -/
  nackEcnFeedback : Bool := false
  /-- `a=rtcp-xr:ecn-sum`. -/
  xrEcnSum : Bool := false
  deriving DecidableEq, Repr

/-- A codec of an offer with its ECN adaptation capability. -/
structure EcnCodec where
  codec : Codec
  /-- ECN triggered adaptation is implemented. -/
  adapts : Bool
  /-- The negotiation left only one bit rate. -/
  fixedRate : Bool
  deriving DecidableEq, Repr

/-- ECT capable transport, with the parameters that must be included. -/
@[req "REQ-26114-6.2.2.1-013" "REQ-26114-6.2.2.1-020" "REQ-26114-6.2.2.1-021"
  "REQ-26114-6.2.2.1-022"]
def ecnOfferAttr (feedback xr : Bool) : EcnAttr :=
  { leapOfFaith := true, ect0 := true, nackEcnFeedback := feedback, xrEcnSum := xr }

/-- Feedback messages and ECN summary reports are optional extras of an offer. -/
@[req "REQ-26114-6.2.2.1-023" "REQ-26114-6.2.2.1-024"]
theorem ecnOffer_options (f x : Bool) :
    (ecnOfferAttr f x).nackEcnFeedback = f ∧ (ecnOfferAttr f x).xrEcnSum = x := ⟨rfl, rfl⟩

/-- An offer may list several codecs, only some of which adapt on ECN. -/
@[req "REQ-26114-6.2.2.1-016" "REQ-26114-6.2.2.1-017"]
def mayOfferEcn (codecs : List EcnCodec) : Bool := codecs.any fun c => c.adapts && !c.fixedRate

/-- The answerer picks the codec first, then accepts ECN only if that codec adapts and is not
fixed-rate. Missing feedback support in the offer does not prevent acceptance; the answer
may indicate feedback messages and summary reports. -/
@[req "REQ-26114-6.2.2.1-014" "REQ-26114-6.2.2.1-015" "REQ-26114-6.2.2.1-018"
  "REQ-26114-6.2.2.1-025"]
def answerEcn (selected : EcnCodec) (offer : EcnAttr) (answerFeedback answerXr : Bool) :
    Option EcnAttr :=
  if selected.adapts && !selected.fixedRate then
    some { leapOfFaith := offer.leapOfFaith, ect0 := offer.ect0,
           nackEcnFeedback := offer.nackEcnFeedback && answerFeedback, xrEcnSum := answerXr }
  else none

@[req "REQ-26114-6.2.2.1-026" "REQ-26114-6.2.2.1-027"]
theorem answerEcn_feedback_offered (s : EcnCodec) (o : EcnAttr) (f x : Bool) (a : EcnAttr)
    (h : answerEcn s o f x = some a) :
    a.nackEcnFeedback = (o.nackEcnFeedback && f) ∧ a.xrEcnSum = x := by
  unfold answerEcn at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

theorem answerEcn_fixed_rate (s : EcnCodec) (o : EcnAttr) (f x : Bool)
    (h : s.fixedRate = true) : answerEcn s o f x = none := by
  simp [answerEcn, h]

/-- Symptoms that justify disabling ECN. -/
inductive EcnSymptom where
  | nonEctReceived
  | highLossWithEcn
  /-- The answer accepted ECN for a codec that does not adapt on it. -/
  | unsupportedCodecAccepted
  deriving DecidableEq, Repr

/-- How strongly the offerer is asked to renegotiate. -/
inductive Strength where
  | should | may
  deriving DecidableEq, Repr

/-- Renegotiation to disable ECN: recommended for an unsupported codec, permitted for the
error cases. -/
@[req "REQ-26114-6.2.2.1-019" "REQ-26114-6.2.2.1-028" "REQ-26114-6.2.2.1-029"]
def renegotiateWithoutEcn : EcnSymptom → Strength
  | .unsupportedCodecAccepted => .should
  | .nonEctReceived => .may
  | .highLossWithEcn => .may

end FiveGLean.TS26114
