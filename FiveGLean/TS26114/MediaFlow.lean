/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS26114.Sdp

/-!
# TS 26.114 clauses 7.3.4, 7.3.6 and 7.5: reduced-size RTCP, media packetization, initial codec
mode, synchronization, ECN marking and variable bit rate
-/

namespace FiveGLean.TS26114

open FiveGLean.Spec

/-! ## RTCP for text and reduced-size RTCP (clauses 7.3.4 and 7.3.6) -/

/-- RTCP reporting for text follows the general recommendations: it is sent when the RTCP
bandwidth is not zero. -/
@[req "REQ-26114-7.3.4-001"]
def textRtcpSent (rtcpBandwidth : Nat) : Bool := 0 < rtcpBandwidth

/-- The offer of reduced-size RTCP (`a=rtcp-rsize`) offers AVPF. -/
@[req "REQ-26114-7.3.6-001" "REQ-26114-7.3.6-002" "REQ-26114-7.3.6-007"
  "REQ-26114-7.3.6-008"]
def rsizeOfferValid (rsize avpfOffered : Bool) : Bool := !rsize || avpfOffered

/-- Reduced-size RTCP is used only if both offer and answer carry the attribute; an accepting
answerer includes it. -/
@[req "REQ-26114-7.3.6-004" "REQ-26114-7.3.6-005"]
def rsizeNegotiated (offered answered : Bool) : Bool := offered && answered

/-- A receiver parses report blocks even with mandatory RFC 3550 items missing. -/
@[req "REQ-26114-7.3.6-003" "REQ-26114-7.3.6-006"]
def acceptsReducedPacket (rsize hasSr hasCname : Bool) : Bool := rsize || (hasSr && hasCname)

/-- An RTCP packet of the sender: adaptation feedback or regular. -/
structure RtcpPacket where
  adaptation : Bool
  compound : Bool
  octets : Nat
  deriving DecidableEq, Repr

/-- Order of transmission: adaptation feedback first, the others serially. -/
@[req "REQ-26114-7.3.6-010" "REQ-26114-7.3.6-009"]
def sendOrder (queue : List RtcpPacket) : List RtcpPacket :=
  queue.filter (·.adaptation) ++ queue.filter (fun p => !p.adaptation)

theorem sendOrder_perm (q : List RtcpPacket) : (sendOrder q).Perm q :=
  List.filter_append_perm _ q

/-- Stacked packets (semi-compound) fit under the size limit of a reduced-size packet and are
not larger than a regular compound one. -/
@[req "REQ-26114-7.3.6-011" "REQ-26114-7.3.6-012"]
def stackValid (packets : List Nat) (limit compoundOctets : Nat) : Bool :=
  decide (packets.sum ≤ limit) && decide (packets.sum ≤ compoundOctets)

/-- The first packet is a full compound packet with SR or RR and CNAME; compound packets go on
regularly, `trr-int` bounding their minimum interval. -/
@[req "REQ-26114-7.3.6-013" "REQ-26114-7.3.6-014" "REQ-26114-7.3.6-015"]
def firstIsCompound (sent : List RtcpPacket) : Bool := sent.head?.all (·.compound)

@[req "REQ-26114-7.3.6-016" "REQ-26114-7.3.6-017"]
def useReducedSize (negotiated verificationFailed : Bool) : Bool :=
  negotiated && !verificationFailed

/-! ## Speech packetization (clause 7.5.2.1) -/

inductive SpeechAccess where
  | default_ | hspaEutranNr | egprs | gip
  deriving DecidableEq, Repr

/-- Frames per packet: what the sender should send and the receiver should request. -/
structure FramesPolicy where
  send : Nat × Nat
  request : Nat × Nat
  deriving DecidableEq, Repr

/-- One frame by default, two on EGPRS, 0 to 4 non-redundant on GIP (requesting 1 to 4). -/
@[req "REQ-26114-7.5.2.1.2.3-001" "REQ-26114-7.5.2.1.4-001" "REQ-26114-7.5.2.1.5-001"
  "REQ-26114-7.5.2.1.1-001"]
def framesPolicy : SpeechAccess → FramesPolicy
  | .default_ | .hspaEutranNr => ⟨(1, 1), (1, 1)⟩
  | .egprs => ⟨(2, 2), (2, 2)⟩
  | .gip => ⟨(0, 4), (1, 4)⟩

/-- A receiver accepts up to 12 frames in a packet. -/
@[req "REQ-26114-7.5.2.1.2.3-002" "REQ-26114-7.5.2.1.4-002" "REQ-26114-7.5.2.1.5-002"
  "REQ-26114-7.5.2.1.5-003"]
def acceptsFrames (n : Nat) : Bool := n ≤ 12

/-- With application-layer redundancy: at most 12 frames, at most 4 non-redundant. -/
def redundantPacketValid (primary redundant : Nat) : Bool :=
  primary ≤ 4 && acceptsFrames (primary + redundant)

/-! ## Codec mode requests (clauses 7.5.2.1.2.1 and 7.5.2.1.2.2) -/

/-- Encapsulation defaults and payload format of AMR and AMR-WB when nothing else is known. -/
@[req "REQ-26114-7.5.2.1.2.1-001" "REQ-26114-7.5.2.1.2.1-005" "REQ-26114-7.5.2.1.2.1-002"
  "REQ-26114-7.5.2.1.2.1-004"]
def defaultOctetAlign (sessionRequiresOctetAlign : Bool) : Bool := sessionRequiresOctetAlign

/-- CMR value 15 means no request. -/
def noRequest : Nat := 15

/-- The CMR a receiver sends: no request (or the highest mode) when the highest mode of the set
is acceptable, else the highest acceptable one. -/
@[req "REQ-26114-7.5.2.1.2.2-001" "REQ-26114-7.5.2.1.2.2-002"]
def cmrToSend (modeSet : List Nat) (acceptableMax : Nat) : Option Nat :=
  if modeSet.max?.all (· ≤ acceptableMax) then some noRequest
  else (modeSet.filter (· ≤ acceptableMax)).max?

/-- The highest mode usable after a CMR: the highest of the set not above the request, and the
highest of the set without one. The sender may always go lower. -/
@[req "REQ-26114-7.5.2.1.2.1-003" "REQ-26114-7.5.2.1.2.2-004" "REQ-26114-7.5.2.1.2.2-007"
  "REQ-26114-7.5.2.1.2.2-003"]
def highestSendMode (modeSet : List Nat) (cmr : Option Nat) : Option Nat :=
  match cmr with
  | none => modeSet.max?
  | some c => if c = noRequest then modeSet.max? else (modeSet.filter (· ≤ c)).max?

theorem highestSendMode_le_cmr (s : List Nat) (c m : Nat) (hc : c ≠ noRequest)
    (h : highestSendMode s (some c) = some m) : m ≤ c ∧ m ∈ s := by
  simp only [highestSendMode, ite_eq_right hc] at h
  have := List.max?_mem h
  simp only [List.mem_filter, decide_eq_true_eq] at this
  exact ⟨this.2, this.1⟩

/-- CMRs are accepted in every RTP payload and, with RTCP-APP support, in every APP packet. -/
@[req "REQ-26114-7.5.2.1.2.2-005" "REQ-26114-7.5.2.1.2.2-006"]
def cmrAccepted (fromRtcpApp supportsApp : Bool) : Bool := !fromRtcpApp || supportsApp

/-! ## Initial codec mode (clauses 7.5.2.1.6 to 7.5.2.1.10) -/

/-- The ICM of a mode set listed by increasing bit rate. -/
@[req "REQ-26114-7.5.2.1.6-006" "REQ-26114-7.5.2.1.6-007" "REQ-26114-7.5.2.1.6-008"]
def icm (modes : List Nat) : Option Nat :=
  if modes.length ≤ 3 then modes.head? else modes[1]?

theorem icm_mem (l : List Nat) (m : Nat) (h : icm l = some m) : m ∈ l := by
  unfold icm at h
  split at h
  · exact List.mem_of_head? h
  · exact List.mem_of_getElem? h

/-- Initial waiting times (also between up-switches): 600 ms, 500 ms with ECN, unless configured
otherwise. -/
def initialWaitMs (ecn : Bool) (configured : Option Nat) : Nat :=
  configured.getD (if ecn then 500 else 600)

/-- The first position (in the mode set) used at time `t`, before any down-switch and without
rate control information: the ICM, then one step up per waiting time. -/
@[req "REQ-26114-7.5.2.1.6-001" "REQ-26114-7.5.2.1.6-003" "REQ-26114-7.5.2.1.6-004"
  "REQ-26114-7.5.2.1.6-005"]
def initialPosition (icmPos count wait t : Nat) : Nat := min (icmPos + t / wait) (count - 1)

theorem initialPosition_lt (i n w t : Nat) (h : 0 < n) : initialPosition i n w t < n := by
  unfold initialPosition; omega

theorem initialPosition_start (i n w t : Nat) (hi : i < n) (ht : t < w) :
    initialPosition i n w t = i := by
  unfold initialPosition
  rw [Nat.div_eq_of_lt ht]
  omega

/-- What ends the restriction to the ICM. -/
inductive RateInfo where
  | cmr (v : Nat) | qualityFeedback | none_
  deriving DecidableEq, Repr

@[req "REQ-26114-7.5.2.1.6-002"]
def isRateControlInfo : RateInfo → Bool
  | .cmr v => v != noRequest
  | .qualityFeedback => true
  | .none_ => false

/-- The ICM of EVS AMR-WB IO follows the AMR-WB rule; for EVS Primary and IVAS the initial rate
is aligned with the GBR if it is below the MBR, and the initial audio bandwidth is the highest
negotiated at that rate. -/
@[req "REQ-26114-7.5.2.1.8-001" "REQ-26114-7.5.2.1.8-002" "REQ-26114-7.5.2.1.8-003"
  "REQ-26114-7.5.2.1.10-001"]
def initialBitrate (rates : List Nat) (gbr mbr : Option Nat) : Option Nat :=
  match gbr, mbr with
  | some g, some m => if g < m then (rates.filter (· ≤ g)).max? else rates.max?
  | _, _ => rates.max?

/-- IVAS immersive start: the most preferred immersive format, its widest bandwidth. -/
@[req "REQ-26114-7.5.2.1.10-002" "REQ-26114-7.5.2.1.9-001"]
def initialFormat (preferred : List String) : Option String := preferred.head?

/-! ## Video and text packetization (clauses 7.5.2.2 and 7.5.2.3) -/

/-- One RTP packet per coded segment (slice or slice segment), smaller than the MTU. -/
@[req "REQ-26114-7.5.2.2-001" "REQ-26114-7.5.2.2-002" "REQ-26114-7.5.2.2-003"
  "REQ-26114-7.5.2.2-004"]
def packetizeSegments (segments : List Nat) (header : Nat) : List Nat :=
  segments.map (· + header)

@[req "REQ-26114-7.5.2.2-005"]
def packetsBelowMtu (packets : List Nat) (mtu : Nat) : Bool := packets.all (· < mtu)

/-- Text rates, in characters per second: at most 30 sent; 30 must be received, 90 may be, and
`cps` of the `t140` format says which. -/
@[req "REQ-26114-7.5.2.3-001" "REQ-26114-7.5.2.3-002"]
def textSendRateValid (cps : Nat) : Bool := cps ≤ 30

@[req "REQ-26114-7.5.2.3-003" "REQ-26114-7.5.2.3-004"]
def textReceiveCps (supportsMultiparty : Bool) : Nat := if supportsMultiparty then 90 else 30

/-! ## Synchronization and ECN marking (clauses 7.5.3 and 7.5.4) -/

/-- Sender reports synchronize media and are sent early for new components. -/
@[req "REQ-26114-7.5.3.1-001" "REQ-26114-7.5.3.1-002"]
def newComponentsNeedingSr (started reported : List Nat) : List Nat :=
  started.filter (fun s => !reported.contains s)

/-- The IP ECN field. -/
inductive Ecn where
  | notEct | ect1 | ect0 | ce
  deriving DecidableEq, Repr

/-- With negotiated ECN, every packet is ECT(0) until the session ends or ECN is dropped. -/
@[req "REQ-26114-7.5.4-001" "REQ-26114-7.5.4-002"]
def markPacket (ecnNegotiated : Bool) : Ecn := if ecnNegotiated then .ect0 else .notEct

/-! ## Variable bit rate (clause 7.5.5) -/

/-- The maximum sending bandwidth: `b=AS`, or the bearer's MBR after RTCP, whichever is
smaller. -/
@[req "REQ-26114-7.5.5.2-001"]
def maxAllowedKbps (bAS : Nat) (mbrAfterRtcp : Option Nat) : Nat :=
  mbrAfterRtcp.elim bAS (min bAS)

/-- Bits of the packets sent in the window of `T` ms ending at `now` (a packet is `(time,
bits)`). -/
def windowBits (packets : List (Nat × Nat)) (t now : Nat) : Nat :=
  ((packets.filter fun p => now < p.1 + t && p.1 ≤ now).map (·.2)).sum

/-- The average over the sliding window (default 2000 ms; bits per ms are kbit/s) does not
exceed the maximum. -/
@[req "REQ-26114-7.5.5.1-001" "REQ-26114-7.5.5.1-002" "REQ-26114-7.5.5.1-003"
  "REQ-26114-7.5.5.2-002"]
def rateValid (packets : List (Nat × Nat)) (now maxKbps : Nat) (t : Nat := 2000) : Bool :=
  decide (windowBits packets t now ≤ maxKbps * t)

/-- An intra frame after a FIR may be delayed by up to half the averaging window. -/
@[req "REQ-26114-7.5.5.2-003"]
def intraDelayValid (delayMs windowMs : Nat) : Bool := delayMs ≤ windowMs / 2

/-- With source-controlled variable bit rate speech, GBR and MBR cover the highest rate the
mode uses (8 kbit/s for EVS 5.9 VBR), more if a higher mode is negotiated. -/
@[req "REQ-26114-7.5.5.3-001"]
def vbrBearerValid (gbr mbr highestVbrRate : Nat) : Bool :=
  decide (highestVbrRate ≤ gbr) && decide (highestVbrRate ≤ mbr)

end FiveGLean.TS26114
