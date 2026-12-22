/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS26114.Sdp

/-!
# TS 26.114 clauses 7.4.2 to 7.4.8: RTP payload formats and packetization
-/

namespace FiveGLean.TS26114

open FiveGLean.Spec

/-! ## Speech payload formats (clause 7.4.2) -/

/-- The payload format of a negotiated codec (RFC 4867, TS 26.445, TS 26.253, T.140, video). -/
inductive PayloadFormat where
  | rfc4867Amr | rfc4867AmrWb | evs | ivas | rfc6184 | hevc | rfc4103
  deriving DecidableEq, Repr

@[req "REQ-26114-7.4.2-001" "REQ-26114-7.4.2-002" "REQ-26114-7.4.2-003"
  "REQ-26114-7.4.2-004"]
def payloadFormat : Codec → PayloadFormat
  | .amr => .rfc4867Amr
  | .amrWb => .rfc4867AmrWb
  | .evs => .evs
  | .ivas => .ivas
  | .h264Cbp | .h264Chp => .rfc6184
  | .h265Main => .hevc
  | .t140 => .rfc4103

/-- A value of this specification wins over one of RFC 4867. -/
@[req "REQ-26114-7.4.2-005"]
def resolveAmbiguity {α : Type} (here rfc : Option α) : Option α := here.orElse fun _ => rfc

/-- The AMR payload formats to support and to prefer. -/
@[req "REQ-26114-7.4.2-006" "REQ-26114-7.4.2-007" "REQ-26114-7.4.2-016"]
def chooseOctetAlign (allSupportBandwidthEfficient : Bool) : Bool := !allSupportBandwidthEfficient

/-- AMR offers include a bandwidth-efficient payload type (`false` or unspecified), and should
include an octet-aligned one; wideband offers likewise. -/
@[req "REQ-26114-7.4.2-017" "REQ-26114-7.4.2-018"]
def amrFormatsOffered (octetAligns : List (Option Bool)) : Bool × Bool :=
  (octetAligns.any (· != some true), octetAligns.any (· == some true))

/-- The marker bit of AMR is set on the first packet of a talk spurt; EVS and IVAS follow their
payload formats (here the same rule, a parameter of the caller). -/
@[req "REQ-26114-7.4.2-008" "REQ-26114-7.4.2-009" "REQ-26114-7.4.2-010"]
def markerBit (firstOfTalkspurt : Bool) : Bool := firstOfTalkspurt

/-! ### Table 7.1 and packetization -/

inductive AccessTech where
  | unknown | hspaEutranNr | egprs | gip
  deriving DecidableEq, Repr

/-- A row of table 7.1: recommended non-redundant frames, `ptime` choices and `maxptime`. -/
structure Encapsulation where
  frames : Nat × Nat
  ptimes : List Nat
  maxptime : Nat
  deriving DecidableEq, Repr

/-- Table 7.1; the default row applies when the radio technology is unknown. -/
@[req "REQ-26114-7.4.2-011" "REQ-26114-7.4.2-015"]
def table71 : AccessTech → Encapsulation
  | .unknown | .hspaEutranNr => ⟨(1, 1), [20], 240⟩
  | .egprs => ⟨(2, 2), [40], 240⟩
  | .gip => ⟨(1, 4), [20, 40, 60, 80], 240⟩

/-- Non-redundant frames per packet follow the received `ptime`; more are allowed, up to 4. -/
@[req "REQ-26114-7.4.2-012" "REQ-26114-7.4.2-013"]
def primaryFramesValid (ptimeMs primary : Nat) : Bool := ptimeMs / 20 ≤ primary && primary ≤ 4

/-- Any number of redundant frames, as long as the packet (20 ms per frame) does not exceed
`maxptime`. -/
@[req "REQ-26114-7.4.2-014"]
def packetWithinMaxptime (primary redundant maxptimeMs : Nat) : Bool :=
  (primary + redundant) * 20 ≤ maxptimeMs

theorem packet_frames_le (p r m : Nat) (h : packetWithinMaxptime p r m = true) :
    p + r ≤ m / 20 := by
  simp only [packetWithinMaxptime, decide_eq_true_eq] at h; omega

/-! ## Video, text and still images (clauses 7.4.3, 7.4.4, 7.4.8) -/

/-- H.264 packetization modes of RFC 6184. -/
inductive H264Mode where
  | singleNal | nonInterleaved | interleaved
  deriving DecidableEq, Repr

/-- Interleaved mode is not used; receivers support both others, transmitters use either. -/
@[req "REQ-26114-7.4.3-001" "REQ-26114-7.4.3-002" "REQ-26114-7.4.3-003"]
def h264ModeAllowed (m : H264Mode) : Bool := m != .interleaved

/-- H.265 video and still images use the HEVC payload format. -/
@[req "REQ-26114-7.4.3-004" "REQ-26114-7.4.8-001"]
def hevcFormat : PayloadFormat := payloadFormat .h265Main

/-- An RTP stream of real-time text: T.140 (RFC 4103, RFC 9071) is its only payload type, and
redundancy is used. -/
@[req "REQ-26114-7.4.4-001" "REQ-26114-7.4.4-002" "REQ-26114-7.4.4-003"
  "REQ-26114-7.4.4-004"]
def textStreamValid (payloads : List PayloadFormat) (redundancy : Bool) : Bool :=
  payloads == [.rfc4103] && redundancy

/-- Mixing of multiparty text is negotiated with `a=rtt-mixer`; without it, a mixer handles
endpoints that are not multiparty aware. -/
@[req "REQ-26114-7.4.4-005" "REQ-26114-7.4.4-006"]
def textMixing (rttMixerNegotiated multiparty : Bool) : Bool × Bool :=
  (rttMixerNegotiated, multiparty && !rttMixerNegotiated)

/-! ## Coordination of video orientation (clause 7.4.5) -/

/-- The camera, flip and rotation information. The rotation is counter-clockwise, in units of
360/64 degrees (quarter turns are multiples of 16). -/
structure CvoInfo where
  back : Bool := false
  flip : Bool := false
  rotation : Fin 64
  deriving DecidableEq, Repr

/-- The 2-bit granularity byte `0 0 0 0 C F R1 R0`. -/
def encodeCvo2 (back flip : Bool) (quarters : Fin 4) : UInt8 :=
  (if back then 8 else 0) ||| (if flip then 4 else 0) ||| UInt8.ofNat quarters.val

/-- The 6-bit byte `R5 R4 R3 R2 C F R1 R0`: the two high bits of the rotation are in R1 R0. -/
def encodeCvo6 (c : CvoInfo) : UInt8 :=
  UInt8.ofNat (c.rotation.val % 16 * 16) ||| (if c.back then 8 else 0) |||
    (if c.flip then 4 else 0) ||| UInt8.ofNat (c.rotation.val / 16)

def decodeCvo6 (b : UInt8) : CvoInfo :=
  { back := b &&& 8 != 0, flip := b &&& 4 != 0
    rotation := Fin.ofNat 64 ((b.toNat % 4) * 16 + b.toNat / 16) }

/-- Table 7.3 is inverted by decoding, for every rotation, camera and flip. -/
theorem decodeCvo6_encodeCvo6 : ∀ (b f : Bool) (r : Fin 64),
    decodeCvo6 (encodeCvo6 ⟨b, f, r⟩) = ⟨b, f, r⟩ := by decide

/-- Negotiated CVO is signalled, in a one-byte RTP header extension. -/
@[req "REQ-26114-7.4.5-001" "REQ-26114-7.4.5-002"]
def cvoSignalled (negotiated : Bool) : Bool := negotiated

/-- The receiver compensates a counter-clockwise rotation by rotating the other way. -/
@[req "REQ-26114-7.4.5-003" "REQ-26114-7.4.5-004"]
def compensate (rotation : Fin 64) : Fin 64 := 0 - rotation

theorem compensate_cancels : ∀ r : Fin 64, r + compensate r = 0 := by decide

/-- Sensors give the orientation; the sender may choose another source. -/
@[req "REQ-26114-7.4.5-005" "REQ-26114-7.4.5-006"]
def sentRotation (sensor override : Option (Fin 64)) : Option (Fin 64) :=
  override.orElse fun _ => sensor

/-- Six-bit reports come at least as often as 2-bit reports would; a shorter interval only for
a significantly different value. -/
@[req "REQ-26114-7.4.5-007" "REQ-26114-7.4.5-008"]
def mayReportNow (intervalMs twoBitIntervalMs elapsedMs : Nat) (significantChange : Bool) :
    Bool :=
  decide (twoBitIntervalMs ≤ elapsedMs) || (decide (intervalMs ≤ elapsedMs) && significantChange)

/-- With the camera near vertical, keep the last valid value, else a default. -/
@[req "REQ-26114-7.4.5-009" "REQ-26114-7.4.5-010"]
def rotationWhenVertical (lastValid : Option (Fin 64)) (dflt : Fin 64) : Fin 64 :=
  lastValid.getD dflt

/-- An image as a function of the angle of a point, for the rotation and flip order. -/
abbrev Ring := Fin 64 → Nat

def rotate (k : Fin 64) (img : Ring) : Ring := fun a => img (a - k)

def flipH (img : Ring) : Ring := fun a => img (32 - a)

/-- The link image is the upright one flipped, then rotated; the receiver compensates the
rotation first and then flips, which restores the upright image. -/
@[req "REQ-26114-7.4.5-011" "REQ-26114-7.4.5-012"]
theorem flip_then_rotate_restored (k : Fin 64) (img : Ring) :
    flipH (rotate (compensate k) (rotate k (flipH img))) = img := by
  funext a
  have h : ∀ a k : Fin 64, 32 - (32 - a - compensate k - k) = a := by decide
  simp only [flipH, rotate, h]

/-- Where CVO bytes go: the last packet of each key frame, and of another frame only when the
value changed. -/
@[req "REQ-26114-7.4.5-013" "REQ-26114-7.4.5-014"]
def attachCvo (keyFrame lastPacket changed : Bool) : Bool := lastPacket && (keyFrame || changed)

theorem keyFrame_last_carries (c : Bool) : attachCvo true true c = true := by
  cases c <;> rfl

/-- Without CVO, the sender rotates before encoding: switching the signalled resolution when the
receiver accepts both `[x,y]` and `[y,x]`, else keeping the resolution and padding or
cropping. -/
@[req "REQ-26114-7.4.5-015" "REQ-26114-7.4.5-016" "REQ-26114-7.4.5-017"
  "REQ-26114-7.4.5-018"]
def nonCvoResolution (receiverAcceptsBoth : Bool) (quarterTurn : Bool) (w h : Nat) :
    Nat × Nat :=
  if receiverAcceptsBoth && quarterTurn then (h, w) else (w, h)

/-! ## Retransmission and FEC (clauses 7.4.6 and 7.4.7) -/

/-- RTP retransmission (RFC 4588) is used SSRC-multiplexed, by senders and receivers. -/
@[req "REQ-26114-7.4.6-001" "REQ-26114-7.4.6-002"]
def rtxStreamValid (negotiated ssrcMultiplexed : Bool) : Bool := !negotiated || ssrcMultiplexed

/-- FEC uses a separate SSRC-multiplexed stream; other schemes are optional, and any scheme is
negotiated before use. -/
@[req "REQ-26114-7.4.7-001" "REQ-26114-7.4.7-002" "REQ-26114-7.4.7-003"]
def fecUsable (negotiated separateSsrc : Bool) : Bool := negotiated && separateSsrc

end FiveGLean.TS26114
