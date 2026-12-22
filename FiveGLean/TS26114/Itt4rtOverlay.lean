/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 26.114 clauses Y.6.3 to Y.6.7: still backgrounds, overlays, fisheye video, stitching

Still image backgrounds, the `3gpp_overlay` attribute, content replacement, the `3gpp_fisheye`
attribute, network-based stitching and pause of 360-degree media.
-/

namespace FiveGLean.TS26114

open FiveGLean.Spec

/-! ## Still image backgrounds (clause Y.6.3) -/

/-- How a still background is sent: images with the signalling of clauses 5.2.4, 6.2.11 and
7.4.8 when supported, else as a video bitstream. -/
@[req "REQ-26114-Y.6.3-001" "REQ-26114-Y.6.3-002" "REQ-26114-Y.6.3-003"]
def backgroundMedia (imagesSupported : Bool) : String :=
  if imagesSupported then "image sequence" else "video bitstream"

/-- A 360-degree still background is indicated by `3gpp_360video` or `3gpp_fisheye`. -/
@[req "REQ-26114-Y.6.3-004" "REQ-26114-Y.6.3-005"]
def backgroundAttribute (fisheye : Bool) : String :=
  if fisheye then "3gpp_fisheye" else "3gpp_360video"

/-! ## Overlay sources (clause Y.6.4) -/

/-- A media description of the SDP, as far as overlays are concerned. -/
structure OverlayMedia where
  isVideo : Bool
  mid : Option String
  is360 : Bool
  deriving Repr

/-- An overlay source is video (also images, with `imageseq`) with a `mid` and no
`3gpp_360video`. -/
@[req "REQ-26114-Y.6.4.1-001" "REQ-26114-Y.6.4.1-002" "REQ-26114-Y.6.4.2-001"
  "REQ-26114-Y.6.4.2-004"]
def OverlayMedia.canOverlay (m : OverlayMedia) : Bool := m.isVideo && m.mid.isSome && !m.is360

/-- The `mid` of an overlay source associates it with an overlay configuration; images are
indicated by `imageseq`. -/
@[req "REQ-26114-Y.6.4.2-002" "REQ-26114-Y.6.4.2-003" "REQ-26114-Y.6.4.2-005"]
def overlaySourceAttributes (mid : String) (images : Bool) : List String :=
  ["mid:" ++ mid] ++ (if images then ["imageseq"] else [])

/-! ## The `3gpp_overlay` attribute (clause Y.6.4.3) -/

/-- Viewport relative (0) or sphere relative (1) configuration. -/
inductive OverlayType where
  | viewportRelative | sphereRelative
  deriving DecidableEq, Repr

@[req "REQ-26114-Y.6.4.3.1-014" "REQ-26114-Y.6.4.3.1-015"]
def OverlayType.code : OverlayType → Nat
  | .viewportRelative => 0
  | .sphereRelative => 1

/-- The configuration included with each type. -/
@[req "REQ-26114-Y.6.4.3.2-001" "REQ-26114-Y.6.4.3.3-001"]
def OverlayType.configName : OverlayType → String
  | .viewportRelative => "vp_rel_overlay_config"
  | .sphereRelative => "sph_rel_overlay_config"

/-- One `3gpp_overlay` line. -/
structure OverlayLine where
  overlayId : Nat
  freeOverlay : Bool
  type : OverlayType
  deriving Repr

/-- A line with a free overlay has an identifier that is no `mid`; otherwise the identifier is
the `mid` of a source. -/
@[req "REQ-26114-Y.6.4.3.1-006" "REQ-26114-Y.6.4.3.1-007" "REQ-26114-Y.6.4.3.1-008"
  "REQ-26114-Y.6.4.3.1-009"]
def OverlayLine.valid (mids : List Nat) (l : OverlayLine) : Bool :=
  if l.freeOverlay then !mids.contains l.overlayId else mids.contains l.overlayId

/-- Several overlays give several lines, also with one non-zero identifier; the answer keeps one
acceptable line of each identifier. -/
@[req "REQ-26114-Y.6.4.3.1-001" "REQ-26114-Y.6.4.3.1-002" "REQ-26114-Y.6.4.3.1-003"
  "REQ-26114-Y.6.4.3.1-004"]
def linesFor (id : Nat) (lines : List OverlayLine) : List OverlayLine :=
  lines.filter fun l => l.overlayId == id

@[req "REQ-26114-Y.6.4.3.1-005" "REQ-26114-Y.6.4.3.1-010"]
def answerLine (acceptable : OverlayLine → Bool) (id : Nat) (lines : List OverlayLine) :
    Option OverlayLine :=
  (linesFor id lines).find? acceptable

@[req "REQ-26114-Y.6.4.3.1-005"]
theorem answerLine_id (a : OverlayLine → Bool) (id : Nat) (ls : List OverlayLine)
    (l : OverlayLine) (h : answerLine a id ls = some l) : l.overlayId = id := by
  unfold answerLine linesFor at h
  have := List.mem_of_find?_eq_some h
  rw [List.mem_filter] at this
  simpa using this.2

/-- A receiver offering to receive 360 media and overlay sources does not include the attribute;
the sender may then renegotiate; a receiver of sources without it may decline and offer it
again. -/
@[req "REQ-26114-Y.6.4.3.1-011" "REQ-26114-Y.6.4.3.1-012" "REQ-26114-Y.6.4.3.1-013"]
def rxOfferHasOverlayAttribute : Bool := false

/-- The `overlay_info` bits: change of position (b0), switching on and off (b1), and more. -/
structure OverlayInfo where
  bits : BitVec 5
  deriving DecidableEq, Repr

@[req "REQ-26114-Y.6.4.3.1-016" "REQ-26114-Y.6.4.3.4-001" "REQ-26114-Y.6.4.3.4-002"]
def OverlayInfo.mayMove (i : OverlayInfo) : Bool := i.bits.getLsbD 0

def OverlayInfo.maySwitchOff (i : OverlayInfo) : Bool := i.bits.getLsbD 1

#guard (OverlayInfo.mk 0b00001#5).mayMove
#guard !(OverlayInfo.mk 0b00001#5).maySwitchOff

/-- A sphere relative overlay may be rotated and placed at a distance; with the
`timeline_change_flag` set, playback skips the time spent out of view, else it resumes where it
paused. -/
@[req "REQ-26114-Y.6.4.3.2-002" "REQ-26114-Y.6.4.3.2-003" "REQ-26114-Y.6.4.3.2-004"]
def resumeAt (timelineChange : Bool) (pausedAt now : Nat) : Nat :=
  if timelineChange then now else pausedAt

/-- A viewport relative displacement may be negative, reversing its direction. -/
@[req "REQ-26114-Y.6.4.3.3-002" "REQ-26114-Y.6.4.3.3-003"]
def displaced (position displacement : Int) : Int := position + displacement

/-- Overlays with a smaller `layering_order` are in front; the sender decides the order. -/
@[req "REQ-26114-Y.6.4.3.3-004" "REQ-26114-Y.6.4.3.3-005"]
def inFront (orderA orderB : Int) : Bool := decide (orderA < orderB)

/-- An overlay with its priority; 0 is essential. -/
structure Prioritized where
  overlayId : Nat
  priority : Nat
  deriving Repr

/-- With limited decoders, the essential overlays come first; among equal priorities any subset
may be chosen. -/
@[req "REQ-26114-Y.6.4.3.3-006" "REQ-26114-Y.6.4.3.3-007" "REQ-26114-Y.6.4.3.3-008"]
def selectOverlays (capacity : Nat) (os : List Prioritized) : List Prioritized :=
  (os.mergeSort fun a b => decide (a.priority ≤ b.priority)).take capacity

theorem selectOverlays_length (c : Nat) (os : List Prioritized) :
    (selectOverlays c os).length ≤ c := by
  simp [selectOverlays, Nat.min_le_left]

/-- The overlap flag allows the receiver to overlap the overlays of the sender. -/
@[req "REQ-26114-Y.6.4.3.5-001" "REQ-26114-Y.6.4.3.5-002"]
def mayOverlap (flag : Option Bool) : Bool := flag == some true

/-! ## Content replacement (clause Y.6.4.4) -/

/-- Presentation captured in the 360 video is replaced by its original, signalled by its source
with `content:slides`; the replacing client picks a configuration, unless given one. -/
@[req "REQ-26114-Y.6.4.4-001" "REQ-26114-Y.6.4.4-002" "REQ-26114-Y.6.4.4-003"]
def replacementConfig (signalled : Option (Int × Int)) (analysed : Int × Int) : Int × Int :=
  signalled.getD analysed

@[req "REQ-26114-Y.6.4.4-014" "REQ-26114-Y.6.4.4-015"]
theorem replacementConfig_given (c a : Int × Int) : replacementConfig (some c) a = c := rfl

/-- The offer and answer between the terminal (`Tx`) and the MRF with the
`3gpp_360video_replacement` attribute. -/
structure ReplacementNegotiation where
  offerByTx : Bool
  offerHasAttr : Bool
  mrfSupports : Bool
  txAccepts : Bool
  deriving Repr

/-- The attribute in the answer: the MRF answers a supported offer of the terminal, the terminal
accepts an offer of the MRF; an offer without it is answered without it. -/
@[req "REQ-26114-Y.6.4.4-004" "REQ-26114-Y.6.4.4-005" "REQ-26114-Y.6.4.4-007"
  "REQ-26114-Y.6.4.4-012"]
def ReplacementNegotiation.answerHasAttr (n : ReplacementNegotiation) : Bool :=
  n.offerHasAttr && (if n.offerByTx then n.mrfSupports else n.txAccepts && n.mrfSupports)

/-- An offer of the MRF has the attribute only when it supports replacement. -/
@[req "REQ-26114-Y.6.4.4-008" "REQ-26114-Y.6.4.4-011"]
def mrfOfferHasAttr (supports perform : Bool) : Bool := supports && perform

/-- Replacement is performed exactly when both the offer and the answer have the attribute; else
the terminal may send the presentation another way, for instance as an overlay. -/
@[req "REQ-26114-Y.6.4.4-006" "REQ-26114-Y.6.4.4-009" "REQ-26114-Y.6.4.4-010"
  "REQ-26114-Y.6.4.4-013"]
def ReplacementNegotiation.replaces (n : ReplacementNegotiation) : Bool :=
  n.offerHasAttr && n.answerHasAttr

theorem replaces_needs_support (n : ReplacementNegotiation) (h : n.replaces = true) :
    n.mrfSupports = true := by
  obtain ⟨t, o, m, a⟩ := n
  cases t <;> cases o <;> cases m <;> cases a <;>
    simp_all [ReplacementNegotiation.replaces, ReplacementNegotiation.answerHasAttr]

/-! ## Fisheye video (clause Y.6.5) -/

/-- One fisheye circular video: direction, tilt and field of view, in 2⁻¹⁶ degrees. -/
structure FisheyeImage where
  id : String
  azimuth : Int
  elevation : Int
  tilt : Int
  fov : Nat
  deriving Repr

@[req "REQ-26114-Y.6.5.1-005" "REQ-26114-Y.6.5.1-006" "REQ-26114-Y.6.5.1-007"
  "REQ-26114-Y.6.5.1-004"]
def FisheyeImage.valid (f : FisheyeImage) : Bool :=
  decide (-11796480 ≤ f.azimuth) && decide (f.azimuth ≤ 11796479) &&
    decide (-5898240 ≤ f.elevation) && decide (f.elevation ≤ 5898240) &&
    decide (-11796480 ≤ f.tilt) && decide (f.tilt ≤ 11796479) && decide (f.fov ≤ 23592960)

#guard (FisheyeImage.mk "1" 0 0 0 11796480).valid
#guard !(FisheyeImage.mk "1" 11796480 0 0 11796480).valid

/-- The sender offers `3gpp_fisheye` and the receiver answers it; with both attributes offered as
alternatives the answer has only one, and HEVC or AVC with fisheye SEI is then exchanged. -/
@[req "REQ-26114-Y.6.5.1-001" "REQ-26114-Y.6.5.1-002" "REQ-26114-Y.6.5.1-003"]
def answerImmersive (offered : List String) (supported : String → Bool) : Option String :=
  offered.find? supported

/-! ## Network based stitching (clause Y.6.6) -/

/-- A `stitch_group` of the session: the `mid` values of the 2D captures, each of which needs
`mid` and `3gpp-camera-calibration` in its media description. -/
structure CaptureMedia where
  mid : Option String
  hasCalibration : Bool
  deriving Repr

@[req "REQ-26114-Y.6.6-001" "REQ-26114-Y.6.6-002" "REQ-26114-Y.6.6-003" "REQ-26114-Y.6.6-004"]
def validStitchGroup (group : List String) (media : List CaptureMedia) : Bool :=
  !group.isEmpty && group.all fun m =>
    media.any fun c => c.mid == some m && c.hasCalibration

/-- The entrance pupil coefficients enter the distortion equation, and the attribute follows its
ABNF. -/
@[req "REQ-26114-Y.6.6-005" "REQ-26114-Y.6.6-006"]
def entrancePupil (coefficients : List Int) (theta : Int) : Int :=
  (coefficients.zipIdx.map fun (e, i) => e * theta ^ (i + 1)).sum

/-! ## Pausing (clause Y.6.7) -/

/-- The sender declares that it acts on PAUSE and RESUME, the receiver that it sends them, both
with `rtcp-fb ccm pause`. -/
@[req "REQ-26114-Y.6.7-001" "REQ-26114-Y.6.7-002"]
def pauseAttribute (canAct : Bool) : String :=
  "a=rtcp-fb:* ccm pause " ++ (if canAct then "config=1" else "config=2")

end FiveGLean.TS26114
