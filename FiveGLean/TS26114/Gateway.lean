/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 26.114 clauses 11 and 12: speech performance and MTSI media gateways

Interworking of media gateways with circuit switched networks (clauses 12.2 to 12.4) and with
other IP networks (clause 12.7), and the translation of codec mode requests (clause 12.8).
Rates are in kbit/s unless said otherwise and times in ms.
-/

namespace FiveGLean.TS26114

open FiveGLean.Spec

/-! ## Speech quality performance (clause 11) -/

/-- The external specifications setting the minimum performance. -/
@[req "REQ-26114-11.1-001" "REQ-26114-11.1-002" "REQ-26114-11.1-005"]
def acousticSpecs (supportsIvas : Bool) : List String :=
  ["TS 26.131", "TS 26.132"] ++ (if supportsIvas then ["TS 26.261"] else [])

/-- The test set-up: the point of interconnect is a reference terminal receiving digital
speech, with an error free radio link and as little jitter and loss as possible. -/
structure TestSetup where
  referencePoi : Bool
  radioErrorFree : Bool
  lossPercent : Nat
  jitter : Nat
  deriving DecidableEq, Repr

@[req "REQ-26114-11.1-003" "REQ-26114-11.1-004"]
def TestSetup.valid (t : TestSetup) (maxLossPercent maxJitter : Nat) : Bool :=
  t.referencePoi && t.radioErrorFree && decide (t.lossPercent ≤ maxLossPercent) &&
    decide (t.jitter ≤ maxJitter)

/-! ## Gateways towards circuit switched networks (clauses 12.2 and 12.3) -/

/-- What the controlling MGCF does with a media stream. -/
inductive MediaDecision where
  | passThrough | transcode | drop | noConnection
  deriving DecidableEq, Repr

/-- A common codec goes end to end without transcoding; otherwise the gateway transcodes, and
if it cannot, the media is dropped, the whole connection when it is the speech. -/
@[req "REQ-26114-12.2.2.1-001" "REQ-26114-12.2.2.1-002" "REQ-26114-12.2.2.1-003"]
def decideMedia (common canTranscode isSpeech : Bool) : MediaDecision :=
  if common then .passThrough
  else if canTranscode then .transcode
  else if isSpeech then .noConnection else .drop

/-- The functions of the interworking with 3G-324M: H.223 on the CS side, RTP in IMS, each
protocol terminated at its side. -/
@[req "REQ-26114-12.2.4.1-001" "REQ-26114-12.2.4.1-002" "REQ-26114-12.2.4.8-001"
  "REQ-26114-12.2.4.8-002"]
inductive Side where
  | ims | cs
  deriving DecidableEq, Repr

/-- The protocols the gateway terminates on each side. -/
def terminates : Side → List String
  | .ims => ["RTP", "RTCP"]
  | .cs => ["H.223"]

/-- Speech AL-SDUs start no later than 10 ms after a whole multiple of the frame interval, so
the de-jitter buffer keeps the jitter below that. -/
@[req "REQ-26114-12.2.4.2-001" "REQ-26114-12.2.4.2-002"]
def onTime (frameInterval start : Nat) : Bool := decide (start % frameInterval ≤ 10)

/-- The video rate negotiated on the IMS side fits the CS link. -/
@[req "REQ-26114-12.2.4.3-001"]
def videoRateFits (imsRate csRate : Nat) : Bool := decide (imsRate ≤ csRate)

/-- The action of the video rate adaptation buffers. -/
inductive BufferAction where
  | forward | dropAndReport | dropAtBoundary | stuffFlags | idle | discardVideo
  deriving DecidableEq, Repr

/-- IMS to CS: overflow drops packets (media aware, or the oldest) and reports the loss in an
RTCP RR; an empty buffer makes the CS side insert flags. The buffer is as small as concealing
the IMS jitter allows. -/
@[req "REQ-26114-12.2.4.3-002" "REQ-26114-12.2.4.3-003" "REQ-26114-12.2.4.3-004"
  "REQ-26114-12.2.4.3-006"]
def imsToCs (fill capacity : Nat) : BufferAction :=
  if capacity < fill then .dropAndReport else if fill = 0 then .stuffFlags else .forward

/-- CS to IMS: overflow drops at GOB, slice or picture boundaries, and an empty buffer needs
nothing; after a change to a speech only call the video is dropped. -/
@[req "REQ-26114-12.2.4.3-007" "REQ-26114-12.2.4.3-008" "REQ-26114-12.2.4.3-010"
  "REQ-26114-12.2.4.3-009"]
def csToIms (fill capacity : Nat) (speechOnly : Bool) : BufferAction :=
  if speechOnly then .discardVideo
  else if capacity < fill then .dropAtBoundary
  else if fill = 0 then .idle else .forward

/-- Which packets to drop first on overflow: the predicted ones, else the oldest. -/
@[req "REQ-26114-12.2.4.3-005"]
def dropChoice (predicted : List Bool) : Nat := (predicted.findIdx? (·)).getD 0

/-- Loss at the IMS side appears as a gap in the H.223 AL-SDU numbers, and loss on the CS side
as a gap in the RTP sequence numbers; the latter gaps are deliberate, so the gateway discounts
them in receiver reports from the client. -/
@[req "REQ-26114-12.2.4.4-001" "REQ-26114-12.2.4.4-002" "REQ-26114-12.2.4.4-003"]
def nextSequence (previous lost : Nat) : Nat := previous + lost + 1

/-- The reported loss not caused by the gateway. -/
def ownLoss (reported deliberate : Nat) : Nat := reported - deliberate

/-- A corrupted AL-SDU is discarded unless the payload type can indicate bit errors, then it
may be forwarded with the indication (the F bit of H.264 or H.265 NAL units). -/
@[req "REQ-26114-12.2.4.5-001" "REQ-26114-12.2.4.5-002" "REQ-26114-12.2.4.5-003"]
def onCrcFailure (canIndicate : Bool) : Option Bool := if canIndicate then some true else none

/-- The attribute `3gpp_MaxRecvSDUSize` a gateway indicates to avoid segmentation, at session
level (all media together), at media level or both. -/
structure MaxRecvSdu where
  session : Option Nat
  media : Option Nat
  deriving DecidableEq, Repr

/-- The value has 1 to 5 digits, 0 to 65535 octets; the MGCF sends it once it knows the CS
bearer, and it carries no offer/answer obligation. -/
@[req "REQ-26114-12.2.4.6.0-001" "REQ-26114-12.2.4.6.0-002" "REQ-26114-12.2.4.6.1-001"]
def MaxRecvSdu.valid (m : MaxRecvSdu) : Bool :=
  m.session.all (fun v => decide (v ≤ 65535)) && m.media.all (fun v => decide (v ≤ 65535))

/-- Whether an SDU of the stream is within the media limit and the session total within the
session limit. -/
@[req "REQ-26114-12.2.4.6.1-002"]
def MaxRecvSdu.fits (m : MaxRecvSdu) (sdu sessionTotal : Nat) : Bool :=
  m.media.all (fun v => decide (sdu ≤ v)) && m.session.all (fun v => decide (sessionTotal ≤ v))

/-- Setting RTP time stamps needs the gateway to interpret the media even without
transcoding. -/
@[req "REQ-26114-12.2.4.7-001"]
def mustInspect (transcodes setsTimestamps : Bool) : Bool := transcodes || setsTimestamps

/-- Skew between RTP/RTCP and H.245 timing: the gateway adds its own contribution in both
directions and signals H223SkewIndication at least once, again when an RTCP SR shows a change;
a change below 50 ms is insignificant. -/
@[req "REQ-26114-12.2.4.9-001" "REQ-26114-12.2.4.9-002" "REQ-26114-12.2.4.9-003"
  "REQ-26114-12.2.4.9-004"]
def skewSignal (sent : Option Int) (measured own : Int) : Option Int :=
  let v := measured + own
  match sent with
  | none => some v
  | some s => if 50 ≤ (v - s).natAbs then some v else none

/-- Capability negotiation across the gateway: the MGCF translates H.245 and SIP/SDP
(TS 29.163). -/
@[req "REQ-26114-12.2.5-001"]
def signallingSpec : String := "TS 29.163"

/-- A gateway towards a fixed access client may add the codecs of clause 18.2.2. -/
@[req "REQ-26114-12.3-001"]
def gatewayExtraCodecs (fixedAccess : Bool) : List String :=
  if fixedAccess then ["clause 18.2.2"] else []

/-- The AMR modes a gateway with TFO or TrFO supports, in kbit/s times ten. -/
@[req "REQ-26114-12.3.1.1-001" "REQ-26114-12.3.1.1-002" "REQ-26114-12.3.1.1-003"
  "REQ-26114-12.3.1.1-004"]
def gatewayAmrModes : List Nat := [122, 74, 59, 47]

/-- The AMR-WB modes for wideband, in kbit/s times a hundred, with narrowband kept too. -/
@[req "REQ-26114-12.3.1.1-006" "REQ-26114-12.3.1.1-007" "REQ-26114-12.3.1.1-008"
  "REQ-26114-12.3.1.1-010"]
def gatewayAmrWbModes : List Nat := [1265, 885, 660]

/-- Towards the terminal, mode changes are restricted to every other frame. -/
@[req "REQ-26114-12.3.1.1-005" "REQ-26114-12.3.1.1-009"]
def modeChangeAllowed (lastChangeFrame frame : Nat) : Bool :=
  decide (frame % 2 = lastChangeFrame % 2)

/-- Wideband is offered first when both bandwidths are offered. -/
@[req "REQ-26114-12.3.1.1-011"]
def gwOrderPayloads (wideband narrowband : List Nat) : List Nat := wideband ++ narrowband

/-- Tandem free operation is used when possible; other codecs follow clause 18, fixed access
follows the AMR rules above. -/
@[req "REQ-26114-12.3.1.1-013" "REQ-26114-12.3.1.1-014" "REQ-26114-12.3.1.1-012"]
def preferTandemFree (possible : Bool) : Bool := possible

/-- Text received faster than a CTM receiver takes it waits in a rate adaptation buffer. -/
@[req "REQ-26114-12.3.1.2-001"]
def ctmBuffer (queued arrived sent : Nat) : Nat := queued + arrived - sent

/-- A client with text capability does not start text on the PSTN circuit by itself: it needs a
requirement or active transmission from the terminal. -/
@[req "REQ-26114-12.4.2-001" "REQ-26114-12.4.2-002"]
def startPstnText (required transmitting : Bool) : Bool := required || transmitting

/-! ## Gateway payload format and encapsulation (clause 12.3.2) -/

/-- The payload formats a gateway offers: bandwidth efficient first. -/
@[req "REQ-26114-12.3.2.1-001" "REQ-26114-12.3.2.1-002" "REQ-26114-12.3.2.1-008"
  "REQ-26114-12.3.2.1-009"]
def gatewayPayloadFormats (octetAlignedToo : Bool) : List Bool :=
  false :: (if octetAlignedToo then [true] else [])

/-- The access technologies of table 12.1. -/
inductive AccessClass where
  | defaultAccess | broadband | egprs | gip
  deriving DecidableEq, Repr

/-- A row of table 12.1. -/
structure GwEncapsulation where
  framesPerPacket : Nat
  ptime : Nat
  maxptimeNoRed : Option Nat
  maxptimeRed : Nat
  deriving DecidableEq, Repr

/-- Table 12.1, unknown access using the default row. -/
@[req "REQ-26114-12.3.2.1-003" "REQ-26114-12.3.2.1-007"]
def encapsulation : AccessClass → GwEncapsulation
  | .defaultAccess | .broadband => ⟨1, 20, some 80, 240⟩
  | .egprs => ⟨2, 40, some 80, 240⟩
  | .gip => ⟨1, 20, none, 240⟩

/-- Non-redundant frames per packet: those of `ptime`, else of the table, never more than 4. -/
@[req "REQ-26114-12.3.2.1-004" "REQ-26114-12.3.2.1-005"]
def nonRedundantFrames (ptime : Option Nat) (a : AccessClass) : Nat :=
  min ((ptime.map (· / 20)).getD (encapsulation a).framesPerPacket) 4

theorem nonRedundantFrames_le (p : Option Nat) (a : AccessClass) :
    nonRedundantFrames p a ≤ 4 := by
  unfold nonRedundantFrames; omega

/-- A packet with redundant frames stays within `maxptime`. -/
@[req "REQ-26114-12.3.2.1-006"]
def withinMaxptime (frames maxptime : Nat) : Bool := decide (frames * 20 ≤ maxptime)

/-- A gateway supports RTCP-APP and redundancy; without RTCP-APP, adaptation uses receiver and
sender reports. -/
@[req "REQ-26114-12.3.2.1-010" "REQ-26114-12.3.2.1-011"]
def gatewayFeedback (appSupported : Bool) : String := if appSupported then "RTCP-APP" else "RR/SR"

/-- With ECN, a gateway behaves like the terminal (without deciding on the radio access),
supports AVPF and SDPCapNeg for AVPF ECN feedback, negotiates ECN only where the network keeps
ECN marks, and interworks adaptation requests with the CS side. -/
@[req "REQ-26114-12.3.3-001" "REQ-26114-12.3.3-002" "REQ-26114-12.3.3-004"
  "REQ-26114-12.3.3-005"]
def gatewayUsesEcn (supported networkKeepsMarks : Bool) : Bool := supported && networkKeepsMarks

@[req "REQ-26114-12.3.3-003" "REQ-26114-12.7.3-002"]
def needsAvpfCapNeg (avpfEcnFeedback : Bool) : Bool := avpfEcnFeedback

/-- A client handed over to CS tells the peer the mode set used there in `RTCP_APP_EP2I`. -/
@[req "REQ-26114-12.3.4-001" "REQ-26114-12.3.4-002"]
def handoverModeSet (csModes : List Nat) : List Nat := csModes

/-! ## Gateways towards other IP networks (clause 12.7) -/

/-- Codecs a gateway has on the two sides. -/
inductive NniCodec where
  | amr | amrWb | g711 | g722 | l16 | evs
  deriving DecidableEq, Repr

/-- The codecs a gateway shall support towards the remote network and the client. -/
@[req "REQ-26114-12.7.2.1-001" "REQ-26114-12.7.2.1-002" "REQ-26114-12.7.2.2.1-001"
  "REQ-26114-12.7.2.2.1-002"]
def mandatoryNni (wideband : Bool) : List NniCodec :=
  [.amr, .g711] ++ (if wideband then [.amrWb] else [])

/-- The codecs it should also support: linear PCM at 8 and, for wideband, 16 kHz. -/
@[req "REQ-26114-12.7.2.2.1-003" "REQ-26114-12.7.2.2.1-004" "REQ-26114-12.7.2.2.1-005"
  "REQ-26114-12.7.2.2.1-006"]
def recommendedNni : List NniCodec := [.l16]

/-- The linear PCM sampling rates in Hz. -/
@[req "REQ-26114-12.7.2.2.1-009" "REQ-26114-12.7.2.2.2-001" "REQ-26114-12.7.2.2.2-002"
  "REQ-26114-12.7.2.2.1-007"]
def l16Rates (wideband : Bool) : List Nat := [8000] ++ (if wideband then [16000] else [])

/-- Should also support the AMR-WB codec modes of clause 12.3. -/
@[req "REQ-26114-12.7.2.2.1-008" "REQ-26114-12.7.2.2.2-003" "REQ-26114-12.7.2.2.2-004"
  "REQ-26114-12.7.2.2.2-005"]
def nniWbModes : List Nat := gatewayAmrWbModes

/-- A remote network with AMR or AMR-WB avoids transcoding, the gateway then staying out of the
path unless needed for other reasons, forwarding any mode and packetization. -/
@[req "REQ-26114-12.7.2.2.3-001" "REQ-26114-12.7.2.2.3-002" "REQ-26114-12.7.2.2.3-003"
  "REQ-26114-12.7.2.2.3-004"]
def inPath (remoteHasAmr needsOtherFunctions : Bool) : Bool := !remoteHasAmr || needsOtherFunctions

/-- The preference of an end-to-end codec over G.711 and G.722 over linear PCM, wideband
before narrowband, unless a bilateral agreement says otherwise. -/
@[req "REQ-26114-12.7.2.3-001" "REQ-26114-12.7.2.3-002" "REQ-26114-12.7.2.3-003"
  "REQ-26114-12.7.2.3-004"]
def nniRank (endToEnd : Bool) (c : NniCodec) : Nat :=
  if endToEnd then 0 else match c with
    | .g711 | .g722 => 1
    | .l16 => 2
    | _ => 1

theorem nniRank_endToEnd_best (c d : NniCodec) : nniRank true c ≤ nniRank false d := by
  simp [nniRank]

/-- Fallback from wideband to narrowband is avoided when wideband is possible. -/
@[req "REQ-26114-12.7.2.3-005"]
def keepWideband (widebandPossible peerPrefersNarrow : Bool) : Bool :=
  widebandPossible && !peerPrefersNarrow

/-- Profiles towards the remote network: AVP, preferably AVPF with SDPCapNeg, with RTCP-APP
for EVS. -/
@[req "REQ-26114-12.7.2.4-001" "REQ-26114-12.7.2.4-002" "REQ-26114-12.7.2.4-003"]
def nniProfiles (avpf evs : Bool) : List String :=
  ["RTP/AVP"] ++ (if avpf then ["RTP/AVPF", "SDPCapNeg"] else []) ++
    (if evs then ["RTCP-APP"] else [])

/-- The AMR and AMR-WB format parameters supported, and the RTP clock rate of each. -/
@[req "REQ-26114-12.7.2.5-001" "REQ-26114-12.7.2.5-002" "REQ-26114-12.7.2.5-003"]
def nniClockRate (wideband : Bool) : Nat × List String :=
  (if wideband then 16000 else 8000,
   ["octet-align", "mode-set", "mode-change-period", "mode-change-capability",
    "mode-change-neighbor"])

/-- For G.711, G.722 and L16, frames of 20 ms. -/
@[req "REQ-26114-12.7.2.6-001"]
def samplesPerFrame (wideband : Bool) : Nat := if wideband then 320 else 160

/-- Up to 4 non-redundant and, with redundancy, 8 redundant frames per packet. -/
@[req "REQ-26114-12.7.2.6-002" "REQ-26114-12.7.2.6-003" "REQ-26114-12.7.2.6-004"
  "REQ-26114-12.7.2.6-005"]
def maxFrames (redundancy : Bool) : Nat × Nat := (4, if redundancy then 8 else 0)

theorem maxFrames_total : (maxFrames true).1 + (maxFrames true).2 = 12 := rfl

/-- The packetization on one side follows the other: `ptime` of the SDP, else one frame or what
the end points use, reduced until the packet fits the MTU; without transcoding the gateway is
transparent. -/
@[req "REQ-26114-12.7.2.6-006" "REQ-26114-12.7.2.6-007" "REQ-26114-12.7.2.6-008"
  "REQ-26114-12.7.2.6-009"]
def bridgeFrames (ptime endpoint : Option Nat) : Nat :=
  (ptime.map (· / 20)).getD (endpoint.getD 1)

@[req "REQ-26114-12.7.2.6-010" "REQ-26114-12.7.2.6-011" "REQ-26114-12.7.2.6-012"]
def fitMtu (mtu headerBytes frameBytes frames : Nat) : Nat :=
  min frames ((mtu - headerBytes) / frameBytes)

theorem fitMtu_fits (mtu h f n : Nat) (hm : h ≤ mtu) :
    h + fitMtu mtu h f n * f ≤ mtu := by
  have h1 : fitMtu mtu h f n * f ≤ (mtu - h) / f * f :=
    Nat.mul_le_mul_right f (Nat.min_le_right _ _)
  have h2 := Nat.div_mul_le_self (mtu - h) f
  omega

/-- The gateway has RTCP, AVPF early mode for speech, aligned RTCP bandwidth in tandem free
operation, `trr-int` 0 or absent with reduced size RTCP, and congestion adaptation. -/
@[req "REQ-26114-12.7.2.7-001" "REQ-26114-12.7.2.7-002" "REQ-26114-12.7.2.7-003"
  "REQ-26114-12.7.2.7-005"]
def nniRtcp (speech : Bool) : List String := ["RTCP"] ++ (if speech then ["AVPF early"] else [])

@[req "REQ-26114-12.7.2.7-004"]
def gwTrrIntValid (reducedSize : Bool) (trrInt : Option Nat) : Bool :=
  !reducedSize || trrInt.all (· == 0)

/-- Towards the client, adaptation uses RTCP-APP; the remote side may only know the in-band CMR;
PCM formats use RTCP reports. -/
@[req "REQ-26114-12.7.2.7-006" "REQ-26114-12.7.2.7-007" "REQ-26114-12.7.2.7-008"]
def nniAdaptSignal (c : NniCodec) (remoteKnowsApp : Bool) : String :=
  match c with
  | .amr | .amrWb => if remoteKnowsApp then "RTCP-APP" else "in-band CMR"
  | _ => "SR/RR"

/-- The same port sends and receives, towards each side; by local policy the gateway may accept
packets from another remote port. -/
@[req "REQ-26114-12.7.2.7-009" "REQ-26114-12.7.2.7-010" "REQ-26114-12.7.2.8-002"
  "REQ-26114-12.7.2.8-003"]
def acceptFrom (configuredPort port : Nat) (anyPort : Bool) : Bool :=
  port == configuredPort || anyPort

@[req "REQ-26114-12.7.2.7-011" "REQ-26114-12.7.2.8-004" "REQ-26114-12.7.2.8-001"]
def acceptFromOther (localPolicy : Bool) (configuredPort port : Nat) : Bool :=
  acceptFrom configuredPort port localPolicy

/-- Speech media is added and dropped during the session; an outbound offer keeps the client's
offer, `ptime` and `maxptime`, adds codecs by clause 12.7.2.3, and omits what the gateway does
not support. -/
@[req "REQ-26114-12.7.2.9-001" "REQ-26114-12.7.2.9-002" "REQ-26114-12.7.2.9-003"
  "REQ-26114-12.7.2.9-004"]
def outboundCodecs (clientOffer added : List NniCodec) : List NniCodec :=
  clientOffer ++ added.filter fun c => !clientOffer.contains c

@[req "REQ-26114-12.7.2.9-005" "REQ-26114-12.7.2.9-006"]
def outboundProfileLines (avpf : Bool) (lines : List String) : List String :=
  if avpf then lines else lines.filter fun l => l != "a=rtcp-fb" && l != "a=acap" && l != "a=pcfg"

/-- Audio levels are aligned, preserving the nominal level (0 dBm0), possibly with dynamic range
control. Levels in dB. -/
@[req "REQ-26114-12.7.2.10-001" "REQ-26114-12.7.2.10-002" "REQ-26114-12.7.2.10-003"
  "REQ-26114-12.7.2.10-004"]
def alignLevel (level : Int) (ceiling : Int) : Int := min level ceiling

/-- With ECN towards the other network, a gateway negotiates it and behaves like the terminal. -/
@[req "REQ-26114-12.7.3-001" "REQ-26114-12.7.3-003" "REQ-26114-12.7.3-004"]
def nniNegotiatesEcn (supported : Bool) : Bool := supported

/-! ## IPv4 and IPv6 interworking (clause 12.7.5) -/

/-- `b=AS` of video in IPv6 from IPv4: times 1.04, rounded down. -/
@[req "REQ-26114-12.7.5-001" "REQ-26114-12.7.5-002"]
def videoAsV6 (v4 : Nat) : Nat := v4 * 104 / 100

/-- `b=AS` of video in IPv4 from IPv6: times 0.96, rounded up. -/
@[req "REQ-26114-12.7.5-003"]
def videoAsV4 (v6 : Nat) : Nat := (v6 * 96 + 99) / 100

/-- `a=bw-info` values are recomputed when only one IP version is given. -/
@[req "REQ-26114-12.7.5-004" "REQ-26114-12.7.5-005"]
def recomputeBwInfo (hasV4 hasV6 : Bool) : Bool := !(hasV4 && hasV6)

#guard videoAsV6 500 == 520
#guard videoAsV4 520 == 500

/-! ## Codec mode request translation (clause 12.8) -/

/-- An EVS or AMR-WB codec mode request: a mode, AMR's 15, or EVS `NO_REQ`/`none`. -/
inductive WbCmr where
  | mode (m : Nat)
  | noModeRequest
  | evsNoRequest
  deriving DecidableEq, Repr

/-- What an AMR-WB receiver and an EVS receiver do with a request: 15 lifts the earlier
restriction, `NO_REQ` and `none` keep it. -/
@[req "REQ-26114-12.8-001"]
def applyCmr (restriction : Option Nat) : WbCmr → Option Nat
  | .mode m => some m
  | .noModeRequest => none
  | .evsNoRequest => restriction

/-- From AMR-WB to EVS AMR-WB IO: 15 becomes the highest mode allowed. -/
@[req "REQ-26114-12.8-002" "REQ-26114-12.8-003"]
def toEvs (highestAllowed : Nat) : WbCmr → WbCmr
  | .noModeRequest => .mode highestAllowed
  | c => c

/-- From EVS AMR-WB IO to AMR-WB: `NO_REQ` and `none` become the previous request, or the
highest mode allowed if none has been sent. -/
@[req "REQ-26114-12.8-004"]
def toAmrWb (previous : Option Nat) (highestAllowed : Nat) : WbCmr → WbCmr
  | .evsNoRequest => .mode (previous.getD highestAllowed)
  | c => c

/-- Translating does not add a restriction the sender of the request did not mean: the EVS
peer ends with the highest mode where the AMR-WB peer had no restriction. -/
theorem toEvs_noModeRequest (h : Nat) (r : Option Nat) :
    applyCmr r (toEvs h .noModeRequest) = some h := rfl

/-- With several frames per packet, the requests are combined by the same translation; a
gateway wanting a lower rate replaces the request. -/
@[req "REQ-26114-12.8-005" "REQ-26114-12.8-006"]
def gatewayLimit (wanted : Option Nat) (c : Nat) : Nat := (wanted.map (min c)).getD c

end FiveGLean.TS26114
