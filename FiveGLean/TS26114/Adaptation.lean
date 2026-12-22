/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 26.114 clauses 10.1 and 10.2: media adaptation and RTCP-APP adaptation requests

The application data of the "3GM7" RTCP-APP packet as an executable codec with a round-trip
theorem, its SDP negotiation, the receiver rules of each request, the ECN trigger and the
combination of triggers. The identifiers of the requests are those of figures 10.2 to 10.6h.
-/

namespace FiveGLean.TS26114

open FiveGLean.Spec

/-! ## General principles (clause 10.1) -/

/-- What an adaptation acts on. -/
@[req "REQ-26114-10.1-001"]
inductive AdaptDimension where
  | bitRate | packetRate | errorResilience
  deriving DecidableEq, Repr

/-- Adapt only if the session quality is assumed to increase, even if the source bit rate
goes down. -/
@[req "REQ-26114-10.1-001"]
def worthAdapting (qualityNow qualityAdapted : Nat) : Bool := decide (qualityNow < qualityAdapted)

/-- Conservative use: react at once to degrading conditions, go up one careful step at a time
towards the originally negotiated setting. -/
@[req "REQ-26114-10.1-002"]
def conservativeStep (current target negotiated step : Nat) : Nat :=
  if target < current then target else min (min (current + step) target) negotiated

theorem conservativeStep_le_negotiated (c t n s : Nat) (h : c ≤ n) :
    conservativeStep c t n s ≤ n := by
  unfold conservativeStep; split <;> omega

/-! ## The RTCP-APP packet (clause 10.2.1) -/

/-- The name of the packet: 3GPP MTSI Release 7. -/
@[req "REQ-26114-10.2.1.2-002"]
def appName : String := "3GM7"

/-- The RTCP-APP subtype. -/
@[req "REQ-26114-10.2.1.2-001" "REQ-26114-10.2.1.1-001"]
def appSubtype : Nat := 0

/-- The requests of the application data. -/
inductive AppRequest where
  /-- Redundancy: bit `i` asks for the chunk sent `i + 1` packets earlier. -/
  | red (field : BitVec 12)
  /-- Frame aggregation: `data + 1` frames per packet. -/
  | agg (data : BitVec 4)
  /-- AMR, AMR-WB codec mode request. -/
  | cmr (mode : BitVec 4)
  /-- EVS primary rate request. -/
  | eprr (index : BitVec 4)
  /-- EVS bandwidth request: bits NB, WB, SWB, FB from the most significant. -/
  | ebwr (bandwidths : BitVec 4)
  /-- EVS channel aware (partial redundancy) request. -/
  | epred (index : BitVec 4)
  /-- EVS primary to AMR-WB IO switching: mode set and the two mode change flags. -/
  | ep2i (modeSet : BitVec 9) (flags : BitVec 2)
  /-- EVS AMR-WB IO to EVS primary switching. -/
  | ei2p
  /-- IVAS coded format request. -/
  | icf (format : BitVec 4)
  /-- IVAS bit rate request. -/
  | ibr (index : BitVec 4)
  deriving DecidableEq, Repr

/-- The 4-bit `ID` field, 0 being the padding octet. -/
def AppRequest.id : AppRequest → Nat
  | .red _ => 1 | .agg _ => 2 | .cmr _ => 3 | .eprr _ => 4 | .ebwr _ => 5 | .epred _ => 6
  | .ep2i _ _ => 7 | .ei2p => 8 | .icf _ => 9 | .ibr _ => 10

/-- An octet made of an `ID` nibble and a data nibble. -/
def idByte (i d : BitVec 4) : UInt8 := UInt8.ofBitVec (i ++ d)

/-- One request on the wire: one octet, or two for the redundancy and the EP2I requests. The
reserved bit of EP2I is sent as 0, as are the four data bits of EI2P. -/
@[req "REQ-26114-10.2.1.10-005"]
def encodeRequest : AppRequest → List UInt8
  | .red f => [idByte 1 (f.extractLsb' 8 4), UInt8.ofBitVec (f.extractLsb' 0 8)]
  | .agg d => [idByte 2 d]
  | .cmr d => [idByte 3 d]
  | .eprr d => [idByte 4 d]
  | .ebwr d => [idByte 5 d]
  | .epred d => [idByte 6 d]
  | .ep2i m f => [idByte 7 (m.extractLsb' 5 4),
      UInt8.ofBitVec (m.extractLsb' 0 5 ++ f ++ 0#1)]
  | .ei2p => [idByte 8 0]
  | .icf d => [idByte 9 d]
  | .ibr d => [idByte 10 d]

/-- Parsing of the application data: a padding octet is skipped whatever its data bits, the
reserved bit of EP2I and the reserved data of EI2P are ignored, and parsing stops at a
reserved identifier, whose length is unknown. -/
@[req "REQ-26114-10.2.1.2-005" "REQ-26114-10.2.1.10-006"]
def decodeData : List UInt8 → List AppRequest
  | [] => []
  | b :: rest =>
    let d := b.toBitVec.extractLsb' 0 4
    match (b.toBitVec.extractLsb' 4 4).toNat with
    | 0 => decodeData rest
    | 1 => match rest with
      | c :: r => .red (d ++ c.toBitVec) :: decodeData r
      | [] => []
    | 2 => .agg d :: decodeData rest
    | 3 => .cmr d :: decodeData rest
    | 4 => .eprr d :: decodeData rest
    | 5 => .ebwr d :: decodeData rest
    | 6 => .epred d :: decodeData rest
    | 7 => match rest with
      | c :: r =>
        .ep2i (d ++ c.toBitVec.extractLsb' 3 5) (c.toBitVec.extractLsb' 1 2) :: decodeData r
      | [] => []
    | 8 => .ei2p :: decodeData rest
    | 9 => .icf d :: decodeData rest
    | 10 => .ibr d :: decodeData rest
    | _ => []

/-- Zero octets completing the data to a multiple of 32 bits. -/
@[req "REQ-26114-10.2.1.2-004"]
def padding (n : Nat) : List UInt8 := List.replicate ((4 - n % 4) % 4) 0

/-- The application data of a packet carrying the given requests. -/
@[req "REQ-26114-10.2.1.2-003"]
def encodeData (rs : List AppRequest) : List UInt8 :=
  let body := rs.flatMap encodeRequest
  body ++ padding body.length

@[req "REQ-26114-10.2.1.2-003"]
theorem encodeData_length (rs : List AppRequest) : (encodeData rs).length % 4 = 0 := by
  simp only [encodeData, padding, List.length_append, List.length_replicate]
  omega

theorem decodeData_zeros (n : Nat) : decodeData (List.replicate n 0) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, decodeData.eq_def]; simpa using ih

theorem idByte_hi (i d : BitVec 4) : (idByte i d).toBitVec.extractLsb' 4 4 = i :=
  BitVec.extractLsb'_append_eq_left

theorem idByte_lo (i d : BitVec 4) : (idByte i d).toBitVec.extractLsb' 0 4 = d :=
  BitVec.extractLsb'_append_eq_right

theorem decode_encodeRequest (r : AppRequest) (rest : List UInt8) :
    decodeData (encodeRequest r ++ rest) = r :: decodeData rest := by
  have red (f : BitVec 12) : f.extractLsb' 8 4 ++ f.extractLsb' 0 8 = f := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    by_cases h : k < 8
    · simp [h]
    · simp [h, show k - 8 < 4 by omega, show 8 + (k - 8) = k by omega]
  have mode (m : BitVec 9) (f : BitVec 2) :
      m.extractLsb' 5 4 ++ (m.extractLsb' 0 5 ++ f ++ 0#1).extractLsb' 3 5 = m := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    by_cases h : k < 5
    · simp [h, show ¬ 3 + k < 1 by omega]
    · simp [h, show k - 5 < 4 by omega, show 5 + (k - 5) = k by omega]
  have flags (m : BitVec 9) (f : BitVec 2) :
      (m.extractLsb' 0 5 ++ f ++ 0#1).extractLsb' 1 2 = f := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_append]
    simp [hk, show ¬ 1 + k < 1 by omega, show 1 + k - 1 = k by omega]
  cases r <;>
    · simp only [encodeRequest, List.cons_append, List.nil_append]
      rw [decodeData.eq_def]
      simp [idByte_hi, idByte_lo, red, mode, flags]

/-- Decoding the data of a packet gives back its requests, padding included. -/
@[req "REQ-26114-10.2.1.6-002"]
theorem decodeData_encodeData (rs : List AppRequest) : decodeData (encodeData rs) = rs := by
  simp only [encodeData]
  generalize (rs.flatMap encodeRequest).length = n
  induction rs with
  | nil => exact decodeData_zeros _
  | cons r rs ih =>
    rw [List.flatMap_cons, List.append_assoc, decode_encodeRequest, ih]

/-- The packets are sent when the transport conditions ask the end points to adapt, not in
every RTCP packet. -/
@[req "REQ-26114-10.2.1.1-002"]
def carriesApp (adaptationNeeded : Bool) (requests : List AppRequest) : Bool :=
  adaptationNeeded && !requests.isEmpty

/-! ## SDP negotiation (clause 10.2.3) -/

/-- The request names of `a=3gpp_mtsi_app_adapt`. -/
inductive ReqName where
  | redReq | frameAggReq | amrCmr | evsRateReq | evsBandwidthReq | evsParRedReq
  | evsIoModeReq | evsPrimaryModeReq | ivasCodedFrameReq | ivasImmersiveBitRateReq
  deriving DecidableEq, Repr

/-- The token of a name. -/
def ReqName.token : ReqName → String
  | .redReq => "RedReq" | .frameAggReq => "FrameAggReq" | .amrCmr => "AmrCmr"
  | .evsRateReq => "EvsRateReq" | .evsBandwidthReq => "EvsBandwidthReq"
  | .evsParRedReq => "EvsParRedReq" | .evsIoModeReq => "EvsIoModeReq"
  | .evsPrimaryModeReq => "EvsPrimaryModeReq" | .ivasCodedFrameReq => "IvasCodedFrameReq"
  | .ivasImmersiveBitRateReq => "IvasImmersiveBitRateReq"

/-- The name negotiating each request. -/
def AppRequest.reqName : AppRequest → ReqName
  | .red _ => .redReq | .agg _ => .frameAggReq | .cmr _ => .amrCmr | .eprr _ => .evsRateReq
  | .ebwr _ => .evsBandwidthReq | .epred _ => .evsParRedReq | .ep2i _ _ => .evsIoModeReq
  | .ei2p => .evsPrimaryModeReq | .icf _ => .ivasCodedFrameReq
  | .ibr _ => .ivasImmersiveBitRateReq

/-- The value of the attribute, a media level attribute only. -/
@[req "REQ-26114-10.2.3-007"]
def attributeValue (names : List ReqName) : String :=
  String.intercalate "," (names.map ReqName.token)

/-- The attribute of a client that can receive the given requests, sent in the initial offer
or answer whether or not one was received. -/
@[req "REQ-26114-10.2.3-001" "REQ-26114-10.2.3-003"]
def advertised (supported : List ReqName) (_received : Option (List ReqName)) :
    Option (List ReqName) :=
  if supported.isEmpty then none else some supported

/-- The requests that may be sent: those the remote client listed. -/
@[req "REQ-26114-10.2.3-002" "REQ-26114-10.2.3-004"]
def maySend (remote : Option (List ReqName)) (r : AppRequest) : Bool :=
  (remote.getD []).contains r.reqName

/-- The set a client supporting only AMR and AMR-WB offers. -/
@[req "REQ-26114-10.2.3-005"]
def amrOnlyNames : List ReqName := [.redReq, .frameAggReq, .amrCmr]

/-- The set a client supporting AMR, AMR-WB and EVS offers. -/
@[req "REQ-26114-10.2.3-006"]
def amrEvsNames : List ReqName :=
  amrOnlyNames ++ [.evsRateReq, .evsBandwidthReq, .evsParRedReq, .evsIoModeReq,
    .evsPrimaryModeReq]

#guard attributeValue amrOnlyNames == "RedReq,FrameAggReq,AmrCmr"

/-- What a client does when negotiation failed but it sends RTCP-APP all the same. -/
inductive FallbackTrigger where
  | rtcpApp | inBandCmr | senderReceiverReports
  deriving DecidableEq, Repr

/-- It monitors the media: if no request is followed, even partly, the remote client does not
support RTCP-APP and other means are used. -/
@[req "REQ-26114-10.2.3-008" "REQ-26114-10.2.3-009" "REQ-26114-10.2.3-010"]
def fallback (someRequestFollowed : Bool) : List FallbackTrigger :=
  if someRequestFollowed then [.rtcpApp] else [.inBandCmr, .senderReceiverReports]

/-! ## Codec mode, rate and bandwidth requests (clauses 10.2.1.5 to 10.2.1.13) -/

/-- The mode to use when codec mode requests arrive both in the payload and in RTCP-APP (mode
indices increase with the bit rate, 15 meaning no request): the lowest bit rate. -/
@[req "REQ-26114-10.2.1.5-008"]
def combinedCmr (inBand app : Nat) : Nat := min inBand app

theorem combinedCmr_le (a b : Nat) : combinedCmr a b ≤ a ∧ combinedCmr a b ≤ b := by
  unfold combinedCmr; omega

/-- A request in RTCP-APP stays valid until the next one; the sender may use a lower mode. -/
@[req "REQ-26114-10.2.1.5-001"]
def activeCmr (current : Nat) : Option Nat → Nat
  | none => current
  | some m => m

/-- A terminal requests mode adaptation in RTCP-APP when negotiated, unless the in-band
signalling of clause 7.3.2 applies. -/
@[req "REQ-26114-10.2.1.5-002"]
def requestCarriage (negotiated inBandRequired : Bool) : Bool := negotiated && !inBandRequired

/-- How an MTSI gateway interworks with a circuit switched system. -/
inductive CsInterworking where
  /-- With transcoding. -/
  | transcoding
  /-- Tandem or transcoder free operation. -/
  | tfo
  deriving DecidableEq, Repr

/-- The codec mode request a gateway puts in the AMR payload towards the packet side. With
transcoding it sends its requests in RTCP-APP and 15 in the payload; in tandem free operation
it translates the request of the CS side, possibly replaced by a lower one it prefers, and 15
if there is neither. -/
@[req "REQ-26114-10.2.1.5-003" "REQ-26114-10.2.1.5-004" "REQ-26114-10.2.1.5-005"
  "REQ-26114-10.2.1.5-006"]
def gatewayPayloadCmr (w : CsInterworking) (fromCs preferred : Option Nat) : Nat :=
  match w with
  | .transcoding => 15
  | .tfo => match fromCs, preferred with
    | some c, some p => min c p
    | some c, none => c
    | none, some p => p
    | none, none => 15

/-- With tandem free operation the gateway does not use RTCP-APP towards the client. -/
@[req "REQ-26114-10.2.1.5-007" "REQ-26114-10.2.1.5-003"]
def gatewayMayUseApp : CsInterworking → Bool
  | .transcoding => true
  | .tfo => false

/-! ## Redundancy and aggregation (clauses 10.2.1.3, 10.2.1.4 and 10.2.1.6) -/

/-- The payload chunks asked for: `k` packets ago for every set bit `k - 1`. -/
def requestedChunks (field : BitVec 12) : List Nat :=
  ((List.range 12).filter fun i => field.getLsbD i).map (· + 1)

/-- At most 300 % redundancy: no more than three bits set. -/
def redundancyValid (field : BitVec 12) : Bool := decide ((requestedChunks field).length ≤ 3)

#guard requestedChunks 0b000000000101#12 == [1, 3]

/-- The frames per packet asked for, the reserved values giving none. -/
def aggFrames (data : BitVec 4) : Option Nat :=
  if data.toNat < 4 then some (data.toNat + 1) else none

/-- Drop the leading `NO_DATA` frames. -/
def trimLeading : List (Option Nat) → List (Option Nat)
  | none :: rest => trimLeading rest
  | l => l

/-- The frames of a packet, oldest first, `none` being a `NO_DATA` frame, limited to `limit`
frames (`maxptime` or `max-red`): the oldest are removed, then the `NO_DATA` frames at both
ends. -/
@[req "REQ-26114-10.2.1.6-001"]
def limitPayload (limit : Nat) (frames : List (Option Nat)) : List (Option Nat) :=
  let kept := frames.drop (frames.length - limit)
  (trimLeading (trimLeading kept).reverse).reverse

/-- The RTP time stamp moves forward by one frame duration (in clock ticks) for every frame
removed from the beginning. -/
def adjustedTimestamp (first ticksPerFrame : Nat) (frames kept : List (Option Nat)) : Nat :=
  first + ticksPerFrame * (frames.length - kept.length)

/-- A packet with only `NO_DATA` frames is not sent. -/
def worthSending (frames : List (Option Nat)) : Bool := frames.any (·.isSome)

/-- Chunks carry whatever number of frames they were built with. -/
@[req "REQ-26114-10.2.1.6-003"]
def payloadFrames (chunks : List (List (Option Nat))) : List (Option Nat) := chunks.flatten

theorem trimLeading_length (l : List (Option Nat)) : (trimLeading l).length ≤ l.length := by
  induction l with
  | nil => simp [trimLeading]
  | cons a l ih =>
    cases a with
    | none => simp only [trimLeading, List.length_cons]; omega
    | some x => simp [trimLeading]

theorem limitPayload_length (limit : Nat) (f : List (Option Nat)) :
    (limitPayload limit f).length ≤ limit := by
  simp only [limitPayload, List.length_reverse]
  refine Nat.le_trans (trimLeading_length _) ?_
  rw [List.length_reverse]
  refine Nat.le_trans (trimLeading_length _) ?_
  rw [List.length_drop]
  omega

#guard limitPayload 3 [some 1, some 2, none, some 3, none] == [some 3]
#guard limitPayload 4 [some 1, some 2, none, some 3] == [some 1, some 2, none, some 3]

/-! ## EVS and IVAS requests (clauses 10.2.1.7 to 10.2.1.13) -/

/-- EVS primary rates of table 10.1a, in bit/s. -/
def evsRequestRates : List Nat :=
  [5900, 7200, 8000, 9600, 13200, 16400, 24400, 32000, 48000, 64000, 96000, 128000]

/-- IVAS immersive rates of table 10.1.d, in bit/s. -/
def ivasRequestRates : List Nat :=
  [13200, 16400, 24400, 32000, 48000, 64000, 80000, 96000, 128000, 160000, 192000, 256000,
    384000, 512000]

/-- The rate a sender uses after a request: the highest negotiated rate at or below the
requested one, possibly lower than requested. -/
@[req "REQ-26114-10.2.1.7-001" "REQ-26114-10.2.1.7-002" "REQ-26114-10.2.1.13-001"
  "REQ-26114-10.2.1.13-002"]
def rateAfterRequest (table negotiated : List Nat) (index : Nat) : Option Nat :=
  table[index]?.bind fun r => (negotiated.filter fun x => decide (x ≤ r)).max?

#guard rateAfterRequest evsRequestRates [7200, 13200, 24400] 5 == some 13200
#guard rateAfterRequest ivasRequestRates [32000] 0 == none

/-- The bandwidths used after a request: those requested that were negotiated. -/
@[req "REQ-26114-10.2.1.8-001"]
def bandwidthsAfterRequest (requested negotiated : BitVec 4) : BitVec 4 :=
  requested &&& negotiated

/-- The narrowband bit of the bandwidth request. -/
def narrowband : BitVec 4 := 0b1000

/-- An IVAS immersive receiver asks for narrowband only together with a switch to EVS primary
mode. -/
@[req "REQ-26114-10.2.1.8-002"]
def ivasBandwidthRequestValid (bandwidths : BitVec 4) (alsoSwitchesToEvs : Bool) : Bool :=
  bandwidths &&& narrowband == 0 || alsoSwitchesToEvs

/-- The state a channel aware request implies. -/
structure ChannelAware where
  evsPrimary : Bool
  bitrate : Nat
  widebandOrSuperWideband : Bool
  mono : Bool
  deriving DecidableEq, Repr

/-- A receiver on narrowband or fullband audio, or in IVAS immersive mode, adds a bandwidth
request for wideband or super-wideband to a channel aware request. -/
@[req "REQ-26114-10.2.1.9-001" "REQ-26114-10.2.1.9-002"]
def channelAwareRequestValid (negotiated needsBandwidth : Bool) (bandwidth : Option (BitVec 4)) :
    Bool :=
  negotiated && (!needsBandwidth ||
    match bandwidth with
    | some b => b &&& 0b0110 != 0 && b &&& 0b1001 == 0
    | none => false)

/-- What a receiver does with an EP2I request: a zero mode set is ignored, and only modes
negotiated in SDP are allowed. -/
@[req "REQ-26114-10.2.1.10-001" "REQ-26114-10.2.1.10-002"]
def switchModeSet (requested negotiated : BitVec 9) : Option (BitVec 9) :=
  if requested = 0 then none else some (requested &&& negotiated)

theorem switchModeSet_subset (r n : BitVec 9) (m : BitVec 9) (h : switchModeSet r n = some m) :
    m &&& n = m := by
  unfold switchModeSet at h
  split at h
  · simp at h
  · cases h; rw [BitVec.and_assoc, BitVec.and_self]

/-- An EP2I request should come with a codec mode request; without one, the initial codec mode
rules of clause 7.5.2.1.6 choose the mode. -/
@[req "REQ-26114-10.2.1.10-003" "REQ-26114-10.2.1.10-004"]
def modeAfterSwitch (cmr : Option Nat) (initialCodecMode : Nat) : Nat := cmr.getD initialCodecMode

/-- A coded format request asks for an IVAS immersive format, from another immersive format or
from the EVS modes, within the negotiated ones. -/
@[req "REQ-26114-10.2.1.12-001" "REQ-26114-10.2.1.12-002"]
def codedFormatAllowed (negotiated : List Nat) (format : Nat) : Bool :=
  decide (format < 7) && negotiated.contains format

/-- In an EVS mode a coded format request and a bit rate request go together. -/
@[req "REQ-26114-10.2.1.12-003" "REQ-26114-10.2.1.13-003"]
def evsModeRequestsValid (rs : List AppRequest) : Bool :=
  rs.any (fun r => r.reqName == .ivasCodedFrameReq) ==
    rs.any (fun r => r.reqName == .ivasImmersiveBitRateReq)

/-- A sender in an EVS mode receiving a coded format request without a bit rate request uses
the initial codec mode rules of clause 7.5.2.1.10. -/
@[req "REQ-26114-10.2.1.12-004"]
def ivasRateAfterFormat (requestedRate : Option Nat) (initialRate : Nat) : Nat :=
  requestedRate.getD initialRate

/-! ## Triggers, ECN and combination (clauses 10.2.0, 10.3.8 and 10.5) -/

/-- The sources of an adaptation decision. -/
inductive Trigger where
  | anbr | ecn | packetLoss | jitter | rateDifference | packetRateDifference | playoutMargin
  deriving DecidableEq, Repr

/-- The signalling back to the sender does not depend on which trigger decided; an ANBR for
the downlink results in a codec mode request. -/
@[req "REQ-26114-10.2.0-001" "REQ-26114-10.2.0-002" "REQ-26114-10.2.0-003"]
def speechRequest (appNegotiated : Bool) (_t : Trigger) (mode : Nat) : AppRequest ⊕ Nat :=
  if appNegotiated then .inl (.cmr (BitVec.ofNat 4 mode)) else .inr mode

/-- With several algorithms the allowed rate is no higher than the rate of each. -/
@[req "REQ-26114-10.2.0-014" "REQ-26114-10.3.8-015"]
def allowedRate (negotiated : Nat) (rates : List Nat) : Nat := rates.foldl min negotiated

theorem foldl_min_le (l : List Nat) (n : Nat) :
    l.foldl min n ≤ n ∧ ∀ r ∈ l, l.foldl min n ≤ r := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    have h := ih (min n a)
    refine ⟨?_, ?_⟩
    · simp only [List.foldl_cons]; omega
    · intro r hr
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hr with rfl | hr
      · omega
      · exact h.2 r hr

@[req "REQ-26114-10.2.0-014"]
theorem allowedRate_le (n : Nat) (rates : List Nat) (r : Nat) (h : r ∈ rates) :
    allowedRate n rates ≤ r :=
  (foldl_min_le rates n).2 r h

/-- The configuration of ECN triggered adaptation, rates in bit/s. -/
structure EcnConfig where
  minRate : Nat
  /-- Waiting time in ms before an up-switch, `none` for the whole session. -/
  congestionWait : Option Nat := some 5000
  deriving DecidableEq, Repr

/-- Speech: the default minimum rate is that of the initial codec mode; operator values (for
example from OMA-DM) replace it. -/
@[req "REQ-26114-10.2.0-004" "REQ-26114-10.2.0-005" "REQ-26114-10.2.0-006"
  "REQ-26114-10.2.0-009"]
def speechEcnConfig (initialModeRate : Nat) (configured : Option EcnConfig) : EcnConfig :=
  configured.getD ⟨initialModeRate, some 5000⟩

/-- Video: the minimum rate is the larger of the relative one (a percentage of the negotiated
rate, by default that of the initial codec rate, else 50 %) and the absolute one, 48 kbit/s
by default. -/
@[req "REQ-26114-10.3.8-005" "REQ-26114-10.3.8-007" "REQ-26114-10.3.8-009"
  "REQ-26114-10.3.8-011"]
def videoEcnMinRate (negotiated : Nat) (initialPercent : Option Nat)
    (absolute : Nat := 48000) : Nat :=
  max (negotiated * initialPercent.getD 50 / 100) absolute

#guard videoEcnMinRate 512000 none == 256000
#guard videoEcnMinRate 64000 none == 48000

/-- With additional bandwidth information, the Minimum Desired Bandwidth matches the minimum
rate of ECN adaptation. -/
@[req "REQ-26114-10.2.0-015" "REQ-26114-10.1-003" "REQ-26114-10.2.0-008"]
def bwInfoAligned (c : EcnConfig) (minDesired : Nat) : Bool := c.minRate == minDesired

/-- The state of the ECN trigger at one client: times in ms. -/
structure EcnState where
  rate : Nat
  /-- End of the current congestion event. -/
  eventEnd : Option Nat := none
  deriving DecidableEq, Repr

/-- A marking within one round-trip time of the current event belongs to it. -/
def sameEvent (s : EcnState) (now rtt : Nat) : Bool :=
  match s.eventEnd with
  | some e => decide (now ≤ e + rtt)
  | none => false

/-- A congestion event sends one request for a lower rate, never below the minimum, unless the
client already operates at the minimum or below. The requested rate is `lower`. -/
@[req "REQ-26114-10.2.0-007" "REQ-26114-10.2.0-012" "REQ-26114-10.3.8-006"
  "REQ-26114-10.3.8-013"]
def onEcnCe (c : EcnConfig) (s : EcnState) (now rtt lower : Nat) : EcnState × Option Nat :=
  if sameEvent s now rtt then ({ s with eventEnd := some now }, none)
  else if s.rate ≤ c.minRate then ({ s with eventEnd := some now }, none)
  else
    let r := max c.minRate (min lower s.rate)
    ({ rate := r, eventEnd := some now }, some r)

@[req "REQ-26114-10.3.8-008" "REQ-26114-10.2.0-007"]
theorem onEcnCe_ge_min (c : EcnConfig) (s : EcnState) (now rtt lower r : Nat)
    (h : (onEcnCe c s now rtt lower).2 = some r) : c.minRate ≤ r := by
  unfold onEcnCe at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · simp only [Option.some.injEq] at h; omega

/-- No up-switch during the waiting time after a congestion event, ever if the waiting time is
infinite. -/
@[req "REQ-26114-10.2.0-010" "REQ-26114-10.2.0-013" "REQ-26114-10.3.8-010"
  "REQ-26114-10.3.8-014"]
def upSwitchAllowed (c : EcnConfig) (s : EcnState) (now : Nat) : Bool :=
  match s.eventEnd, c.congestionWait with
  | none, _ => true
  | some _, none => false
  | some e, some w => decide (e + w ≤ now)

/-- ECN comes on top of at least one other trigger at the receiver, the sender also watching
the RTCP reports. -/
@[req "REQ-26114-10.3.8-001" "REQ-26114-10.3.8-002" "REQ-26114-10.3.8-003"]
def receiverTriggersValid (triggers : List Trigger) : Bool := triggers.any (· != .ecn)

/-- ANBR is independent of ECN markings: each gives its own rate and the lowest applies. -/
@[req "REQ-26114-10.3.8-004" "REQ-26114-10.3.8-012" "REQ-26114-10.2.0-011"]
def ecnAndAnbr (negotiated ecnRate anbrRate : Nat) : Nat :=
  allowedRate negotiated [ecnRate, anbrRate]

/-- The ECN field of a packet after a congested node: "Congestion Experienced" only for ECN
capable packets. -/
@[req "REQ-26114-10.5-001"]
def markCongestion (ecnField : BitVec 2) (congested : Bool) : BitVec 2 :=
  if congested && ecnField != 0 then 0b11 else ecnField

/-- Congestion experienced asks for an adaptation request. -/
@[req "REQ-26114-10.5-002"]
def needsRequest (ecnField : BitVec 2) : Bool := ecnField == 0b11

end FiveGLean.TS26114
