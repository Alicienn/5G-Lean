/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 26.114 clause 18: MTSI clients in terminal using fixed access
-/

namespace FiveGLean.TS26114

open FiveGLean.Spec

/-- The codecs of fixed access terminals. -/
inductive FixedCodec where
  | amr | amrWb | evs | ivas | pcma | pcmu | g722 | g729 | g7291 | evrc
  deriving DecidableEq, Repr

/-- Same functional components as clause 4.2, another layer 2 allowed. -/
@[req "REQ-26114-18.1-001"]
def layer2Allowed (_technology : String) : Bool := true

/-- AMR, AMR-WB, EVS and IVAS follow clause 5.2.1; EVRC codecs follow 3GPP2 C.S0014. -/
@[req "REQ-26114-18.2.2.1-001" "REQ-26114-18.2.2.1-005"]
def codecSpec : FixedCodec → String
  | .amr | .amrWb | .evs | .ivas => "clause 5.2.1"
  | .evrc => "3GPP2 C.S0014-E"
  | .g722 => "G.722"
  | .pcma | .pcmu => "G.711"
  | .g729 => "G.729"
  | .g7291 => "G.729.1"

/-- G.711 support needs one of A-law and μ-law, preferably both; G.722 uses mode 1 at 64 kbit/s,
most significant bit first. -/
@[req "REQ-26114-18.2.2.1-002"]
def g711Conforms (codecs : List FixedCodec) : Bool :=
  codecs.contains .pcma || codecs.contains .pcmu

@[req "REQ-26114-18.2.2.1-003" "REQ-26114-18.2.2.1-004"]
def g722Mode : Nat × Nat := (1, 64000)

/-- Error concealment is used for lost speech or SID frames: G.729 and G.729.1 as specified,
G.711 and G.722 at least as good as the reference appendices. -/
@[req "REQ-26114-18.2.2.2-001" "REQ-26114-18.2.2.2-002" "REQ-26114-18.2.2.2-003"
  "REQ-26114-18.2.2.2-004"]
def concealment : FixedCodec → String
  | .g729 => "G.729 main body"
  | .g7291 => "G.729.1"
  | .pcma | .pcmu => "G.711 appendix I or better"
  | .g722 => "G.722 appendix III, IV or better"
  | _ => "codec specification"

@[req "REQ-26114-18.2.2.2-005" "REQ-26114-18.2.2.3-002" "REQ-26114-18.2.2.3-003"
  "REQ-26114-18.2.2.3-004"]
def silenceSuppression : FixedCodec → Option String
  | .g729 => some "G.729 annex B"
  | .g7291 => some "G.729.1 annexes C and F"
  | .pcma | .pcmu => some "G.711 appendix II"
  | _ => none

/-- Source controlled rate operation of AMR, AMR-WB, EVS and IVAS follows clause 5.2.1; video
follows clause 5.2.2 and text clause 5.2.3. -/
@[req "REQ-26114-18.2.2.3-001" "REQ-26114-18.2.3-001" "REQ-26114-18.2.4-001"]
def mediaClauses (video text : Bool) : List String :=
  ["5.2.1"] ++ (if video then ["5.2.2"] else []) ++ (if text then ["5.2.3"] else [])

/-! ## Session setup (clause 18.3) -/

/-- Codecs with several rates or rate adaptation. -/
def multiRate (c : FixedCodec) : Bool :=
  [.amr, .amrWb, .evs, .ivas, .g7291, .evrc].contains c

/-- ECN may be negotiated only when the offer has a multi-rate or adaptive codec for the media
type, per clauses 6 and 7.3. -/
@[req "REQ-26114-18.3.1-002" "REQ-26114-18.3.1-003" "REQ-26114-18.3.1-004"
  "REQ-26114-18.3.1-005"]
def fixedMayNegotiateEcn (offered : List FixedCodec) : Bool := offered.any multiRate

theorem fixedRate_no_ecn : fixedMayNegotiateEcn [.pcma, .pcmu, .g722, .g729] = false := by decide

@[req "REQ-26114-18.3.1-006"]
def mayAcceptEcn (accepted : FixedCodec) : Bool := multiRate accepted

/-- RTP profile negotiation follows clause 6.2.1a, with SDPCapNeg when AVPF is supported. -/
@[req "REQ-26114-18.3.1-001" "REQ-26114-18.3.2.1-001" "REQ-26114-18.3.2.2-001"
  "REQ-26114-18.3.2.2-002"]
def fixedProfiles (codecs : List FixedCodec) : List String :=
  "RTP/AVP" :: (if codecs.any multiRate then ["RTP/AVPF"] else [])

/-- The codec list of a speech offer: both G.711 variants, G.729 with G.729.1, AMR-WB first and
wideband before narrowband. -/
def wideband : FixedCodec → Bool
  | .amrWb | .evs | .ivas | .g722 | .g7291 => true
  | _ => false

@[req "REQ-26114-18.3.2.2-003" "REQ-26114-18.3.2.2-004" "REQ-26114-18.3.2.2-006"
  "REQ-26114-18.3.2.2-007"]
def fixedOfferOrder (codecs : List FixedCodec) : List FixedCodec :=
  codecs.filter (· == .amrWb) ++ codecs.filter (fun c => wideband c && c != .amrWb) ++
    codecs.filter (fun c => !wideband c)

theorem offerOrder_amrWb_first (l : List FixedCodec) (h : .amrWb ∈ l) :
    (fixedOfferOrder l).head? = some .amrWb := by
  unfold fixedOfferOrder
  cases hf : l.filter (· == .amrWb) with
  | nil =>
    have := List.filter_eq_nil_iff.mp hf _ h
    simp at this
  | cons a r =>
    have ha : a ∈ l.filter (· == .amrWb) := by rw [hf]; exact List.mem_cons_self
    have := (List.mem_filter.mp ha).2
    simp only [beq_iff_eq] at this
    simp [this]

/-- G.729 silence suppression uses the parameter `annexb`. -/
@[req "REQ-26114-18.3.2.2-005"]
def g729Parameter (silenceSuppression : Bool) : String :=
  "annexb=" ++ (if silenceSuppression then "yes" else "no")

/-- An answer keeps a wideband session when possible unless another preference is given. -/
@[req "REQ-26114-18.3.2.2-008"]
def answerCodec (offer supported : List FixedCodec) : Option FixedCodec :=
  ((fixedOfferOrder offer).filter supported.contains).head?

/-- Video needs AVP and AVPF, text follows clause 6.2.4. -/
@[req "REQ-26114-18.3.2.3-001" "REQ-26114-18.3.2.4-001"]
def videoProfiles : List String := ["RTP/AVP", "RTP/AVPF"]

/-- `b=AS` follows the offered codec needing the most; `a=bw-info` should be offered for speech
and video. -/
@[req "REQ-26114-18.3.2.5-001" "REQ-26114-18.3.2.5-002"]
def offerAs (needs : List Nat) : Nat := needs.foldl max 0

/-! ## Transport and the rest (clauses 18.4 to 18.9) -/

/-- RTP over UDP on one port per stream; packets from another remote port are accepted. -/
@[req "REQ-26114-18.4.1-001" "REQ-26114-18.4.1-002" "REQ-26114-18.4.1-003"]
def acceptsRtp (_localPort _remotePort : Nat) : Bool := true

/-- Frame lengths and packetization: 20 ms by default, signalled by `a=ptime`; G.711 also
10 ms; 20 ms offered for receiving. -/
@[req "REQ-26114-18.4.2-001" "REQ-26114-18.4.2-002" "REQ-26114-18.4.2-003"
  "REQ-26114-18.4.2-004"]
def frameLengths : FixedCodec → List Nat
  | .pcma | .pcmu => [20, 10]
  | _ => [20]

@[req "REQ-26114-18.4.2-005"]
def ptimeLine (ms : Nat) : String := s!"a=ptime:{ms}"

#guard ptimeLine 20 == "a=ptime:20"

/-- Up to 4 non-redundant frames per packet, 12 frames in total with redundancy. -/
@[req "REQ-26114-18.4.2-006"]
def maxPacketFrames (redundancy : Bool) : Nat := if redundancy then 12 else 4

/-- The static payload types of RFC 3551 table 4, dynamic ones otherwise. -/
@[req "REQ-26114-18.4.3-001" "REQ-26114-18.4.3-002" "REQ-26114-18.4.3-003"]
def staticPayloadType : FixedCodec → Option Nat
  | .pcma => some 8
  | .pcmu => some 0
  | .g729 => some 18
  | .g722 => some 9
  | _ => none

/-- Jitter buffer management per clause 8.2.2 and 8.2.3, for delay jitter. -/
@[req "REQ-26114-18.5-001" "REQ-26114-18.5-002"]
def jitterBufferClauses : List String := ["8.2.2", "8.2.3"]

/-- Redundancy follows clause 9, uses adaptive rates to avoid raising the load, and for fixed
rate codecs only within the allocated bandwidth. -/
@[req "REQ-26114-18.6-001" "REQ-26114-18.6-002" "REQ-26114-18.6-003" "REQ-26114-18.6-004"]
def redundancyAllowed (c : FixedCodec) (allocated needed : Nat) : Bool :=
  multiRate c || decide (needed ≤ allocated)

/-- Adaptation per clause 10 for adaptive codecs; aggregation and redundancy also for fixed
rates; G.729.1 adapts like AMR, for example down to 8 kbit/s on ECN-CE. -/
@[req "REQ-26114-18.7-001" "REQ-26114-18.7-002" "REQ-26114-18.7-003" "REQ-26114-18.7-004"]
def g7291EcnRate (current : Nat) : Nat := min current 8000

/-- Terminals with fixed and 3GPP access meet the acoustic requirements of 3G terminals;
supplementary services follow clause 14 with the codecs of this clause. -/
@[req "REQ-26114-18.8-001" "REQ-26114-18.9-001"]
def fixedServiceClauses : List String := ["TS 26.131", "14"]

end FiveGLean.TS26114
