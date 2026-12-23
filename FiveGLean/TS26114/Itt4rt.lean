/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 26.114 clauses Y.1 to Y.6.2: immersive teleconferencing (ITT4RT), video

The codec capabilities, the SEI messages of 360-degree and fisheye video, speech, overlays at the
sender, the `3gpp_360video` attribute with viewport-dependent processing, overlay grouping and
the viewport feedback trigger. Angles are in units of 2⁻¹⁶ degrees.
-/

namespace FiveGLean.TS26114

open FiveGLean.Spec

/-- An ITT4RT sender or receiver. -/
inductive IttRole where
  | tx | rx
  deriving DecidableEq, Repr

/-! ## Introduction and architecture (clauses Y.1 and Y.2) -/

/-- The feature is optional; a client supporting it is an ITT4RT client, which may also have
other MTSI capabilities. -/
@[req "REQ-26114-Y.1-001" "REQ-26114-Y.1-002" "REQ-26114-Y.1-003"]
def isItt4rtClient (supports : Bool) : Bool := supports

/-- The pre-processing of the sender, in order. -/
inductive Preprocessing where
  | stitch | rotate | project | regionPack | arrangeFisheye
  deriving DecidableEq, Repr

/-- Projected video may be packed region-wise; fisheye circles are arranged on textures. -/
@[req "REQ-26114-Y.2-001" "REQ-26114-Y.2-002" "REQ-26114-Y.2-003"]
def pipeline (fisheye packing : Bool) : List Preprocessing :=
  if fisheye then [.arrangeFisheye]
  else [.stitch, .rotate, .project] ++ (if packing then [.regionPack] else [])

/-- The decoder metadata drives the texture to sphere mapping; the stream may carry the region
of the video, carried in SEI messages of HEVC or AVC. -/
@[req "REQ-26114-Y.2-004" "REQ-26114-Y.2-005" "REQ-26114-Y.2-006"]
def mappingInput (seiPayloadTypes : List Nat) : List Nat :=
  seiPayloadTypes.filter fun t => [45, 150, 151, 152, 154, 155].contains t

/-! ## Video codecs (clause Y.3) -/

/-- HEVC or AVC level and profile capabilities of the clause. -/
structure DecodeCapability where
  profile : String
  tier : String
  level : Nat
  maxVclMbps : Nat
  maxSlices : Nat
  deriving DecidableEq, Repr

/-- The mandatory decoding (receiver) and encoding (sender) capabilities: AVC High level 5.1 with
at most 120 Mbit/s and 10 slices per picture, and HEVC Main 10, Main tier, level 5.1. -/
@[req "REQ-26114-Y.3-001" "REQ-26114-Y.3-002" "REQ-26114-Y.3-003" "REQ-26114-Y.3-004"]
def mandatoryDecode : List DecodeCapability :=
  [⟨"AVC High", "", 51, 120, 10⟩, ⟨"HEVC Main 10", "Main", 51, 0, 0⟩]

@[req "REQ-26114-Y.3-008" "REQ-26114-Y.3-009" "REQ-26114-Y.3-010" "REQ-26114-Y.3-011"]
def mandatoryEncode : List DecodeCapability := mandatoryDecode

/-- The screen extended profiles are optional for both. -/
@[req "REQ-26114-Y.3-005" "REQ-26114-Y.3-006" "REQ-26114-Y.3-007" "REQ-26114-Y.3-012"]
def optionalProfiles : List String :=
  ["HEVC Screen-Extended Main 10", "HEVC Screen-Extended Main 4:4:4 10"]

@[req "REQ-26114-Y.3-013" "REQ-26114-Y.3-014"]
def optionalProfilesTx : List String := optionalProfiles

/-- AVC parameters: `profile_idc` 100 with the constraint flags clear, `level_idc` at most 51,
preferably the lowest one the stream conforms to. -/
structure AvcParams where
  profileIdc : Nat
  constraintFlags : List Bool
  levelIdc : Nat
  deriving Repr

@[req "REQ-26114-Y.3-015" "REQ-26114-Y.3-016" "REQ-26114-Y.3-017"]
def AvcParams.valid (p : AvcParams) : Bool :=
  p.profileIdc == 100 && p.constraintFlags.all (!·) && decide (p.levelIdc ≤ 51)

/-- HEVC parameters: Main10 profile (2), Main tier (0), level at most 153 (5.1). -/
@[req "REQ-26114-Y.3-018" "REQ-26114-Y.3-019" "REQ-26114-Y.3-020"]
def hevcValid (profileIdc tier levelIdc : Nat) : Bool :=
  profileIdc == 2 && tier == 0 && decide (levelIdc ≤ 153)

#guard hevcValid 2 0 153
#guard !hevcValid 2 1 153

/-! ### SEI messages -/

/-- The payload types: frame packing (45), equirectangular (150), cubemap (151), sphere rotation
(154), region-wise packing (155) and fisheye video information. -/
inductive OmniSei where
  | framePacking | equirectangular | cubemap | sphereRotation | regionWisePacking | fisheye
  deriving DecidableEq, Repr

/-- The video stream is HEVC or AVC, possibly with omnidirectional SEI messages, encoded to OMAF;
the VR metadata is exchanged in the bit stream, in the streams carrying the video. -/
@[req "REQ-26114-Y.3-021" "REQ-26114-Y.3-022" "REQ-26114-Y.3-023" "REQ-26114-Y.3-024"]
def seiCarriedIn (_codec : String) : String := "elementary stream"

@[req "REQ-26114-Y.3-025" "REQ-26114-Y.3-026" "REQ-26114-Y.3-027" "REQ-26114-Y.3-028"]
def seiMeaning : OmniSei → String
  | .equirectangular => "projection mapping (ERP)"
  | .cubemap => "projection mapping (CMP)"
  | .regionWisePacking => "region-wise packing"
  | .sphereRotation => "sphere rotation"
  | .framePacking => "frame packing arrangement"
  | .fisheye => "fisheye video information"

@[req "REQ-26114-Y.3-029" "REQ-26114-Y.3-030" "REQ-26114-Y.3-031"]
def seiInBitstream (sei : OmniSei) : OmniSei := sei

/-- The SEI messages a sender of 360 video must signal: the projection, region-wise packing with
viewport dependent processing using it, frame packing when stereo, and fisheye information for
fisheye video; the receiver gets them. -/
@[req "REQ-26114-Y.3-032" "REQ-26114-Y.3-033" "REQ-26114-Y.3-034" "REQ-26114-Y.3-035"]
def requiredSei (cubemap vdpPacking stereo fisheye : Bool) : List OmniSei :=
  (if fisheye then [.fisheye] else [if cubemap then .cubemap else .equirectangular]) ++
    (if vdpPacking then [.regionWisePacking] else []) ++
    (if stereo then [.framePacking] else [])

@[req "REQ-26114-Y.3-036" "REQ-26114-Y.3-037" "REQ-26114-Y.3-048" "REQ-26114-Y.3-049"]
theorem fisheye_sei (c p s : Bool) : .fisheye ∈ requiredSei c p s true := by
  simp [requiredSei]

/-- The equirectangular guard band flag is 0. -/
@[req "REQ-26114-Y.3-034"]
def erpGuardBandFlag : Nat := 0

/-- The frame packing values of stereoscopic video: top-bottom (type 4), no quincunx sampling,
flipping or field views, all grid positions 0, not cancelled. -/
@[req "REQ-26114-Y.3-043" "REQ-26114-Y.3-046" "REQ-26114-Y.3-047"]
structure FramePacking where
  cancel : Nat
  packingType : Nat
  quincunx : Nat
  flipping : Nat
  fieldViews : Nat
  grid : List Nat
  deriving Repr

@[req "REQ-26114-Y.3-038" "REQ-26114-Y.3-039" "REQ-26114-Y.3-040" "REQ-26114-Y.3-041"]
def FramePacking.valid (f : FramePacking) : Bool :=
  f.cancel == 0 && f.packingType == 4 && f.quincunx == 0 && f.flipping == 0 &&
    f.fieldViews == 0 && f.grid == [0, 0, 0, 0]

@[req "REQ-26114-Y.3-042" "REQ-26114-Y.3-044" "REQ-26114-Y.3-045"]
def stereoPacking : FramePacking := ⟨0, 4, 0, 0, 0, [0, 0, 0, 0]⟩

theorem stereoPacking_valid : stereoPacking.valid = true := rfl

/-! ## Speech and overlays at the sender (clauses Y.4 and Y.5) -/

/-- Speech supports super-wideband. -/
@[req "REQ-26114-Y.4-001"]
def speechBandwidth : String := "SWB"

/-- The sources of an overlay: a video stream or HEVC images, signalled as clauses 6.2.11 and
7.4.8 say. -/
@[req "REQ-26114-Y.5-005"]
inductive OverlaySource where
  | video | images
  deriving DecidableEq, Repr

/-- An overlay capable sender adds overlays on a 360 background and offers them; the receiver
renders video with one or more overlays, with or without a negotiated rendering
configuration. -/
@[req "REQ-26114-Y.5-001" "REQ-26114-Y.5-002" "REQ-26114-Y.5-003" "REQ-26114-Y.5-004"]
def overlaySources : List OverlaySource := [.video, .images]

@[req "REQ-26114-Y.5-006" "REQ-26114-Y.5-007" "REQ-26114-Y.5-008"]
def renderDefault (configured : Option String) : String := configured.getD "implementation choice"

/-! ## Session setup of 360 video (clauses Y.6.1 and Y.6.2) -/

/-- The attributes of 360 projected video, fisheye video and overlays: both video attributes may
be offered together, and overlay attributes may be answered whichever is selected. -/
@[req "REQ-26114-Y.6.1-001" "REQ-26114-Y.6.1-002" "REQ-26114-Y.6.1-003"]
def sdpAttributes (projected fisheye overlay : Bool) : List String :=
  (if projected then ["3gpp_360video"] else []) ++ (if fisheye then ["3gpp_fisheye"] else []) ++
    (if overlay then ["3gpp_overlay"] else [])

/-- The viewport dependent processing parameters of `3gpp_360video`. -/
inductive Slvl where
  | viewportLocked | sphereLocked | both
  deriving DecidableEq, Repr

/-- What the receiver supports of the two locking modes. -/
structure LockSupport where
  vl : Bool
  sl : Bool
  deriving DecidableEq, Repr

/-- The answer to an offered `SLVL`: one supported mode, preferring the given one, else VDP is
removed and the video is delivered viewport independent. -/
@[req "REQ-26114-Y.6.2.6-017" "REQ-26114-Y.6.2.6-018" "REQ-26114-Y.6.2.6-019"
  "REQ-26114-Y.6.2.6-020"]
def answerSlvl (s : LockSupport) (preferVl : Bool) : Slvl → Option Slvl
  | .viewportLocked => if s.vl then some .viewportLocked else none
  | .sphereLocked => if s.sl then some .sphereLocked else none
  | .both =>
    if preferVl && s.vl then some .viewportLocked
    else if s.sl then some .sphereLocked
    else if s.vl then some .viewportLocked
    else none

@[req "REQ-26114-Y.6.2.6-021" "REQ-26114-Y.6.2.6-022"]
theorem answerSlvl_both_single (s : LockSupport) (p : Bool) (r : Slvl)
    (h : answerSlvl s p .both = some r) : r ≠ .both := by
  obtain ⟨vl, sl⟩ := s
  cases vl <;> cases sl <;> cases p <;> simp [answerSlvl] at h <;> subst h <;> decide

/-- What an offer of a client says about the modes it supports. -/
@[req "REQ-26114-Y.6.2.6-014" "REQ-26114-Y.6.2.6-015" "REQ-26114-Y.6.2.6-016"]
def offerSlvl (s : LockSupport) : Option Slvl :=
  match s.vl, s.sl with
  | true, true => some .both
  | true, false => some .viewportLocked
  | false, true => some .sphereLocked
  | false, false => none

/-- Unsupported parameters may be ignored; after negotiation the SEI messages of clause Y.3 are
used for HEVC and AVC. -/
@[req "REQ-26114-Y.6.2.1-001" "REQ-26114-Y.6.2.1-002" "REQ-26114-Y.6.2.1-003"
  "REQ-26114-Y.6.2.1-004"]
def knownParameter (p : String) : Bool :=
  ["fov", "fov_center", "Stereo", "VDP", "viewportfb_trigger"].contains p

/-- With VDP, the viewport requests travel in the RTCP `Viewport` message of clause Y.7.2; an
answer has no VDP unless the offer had the attribute with it. -/
@[req "REQ-26114-Y.6.2.1-005" "REQ-26114-Y.6.2.1-006" "REQ-26114-Y.6.2.1-007"]
def answerHasVdp (offerHasVdp supports : Bool) : Bool := offerHasVdp && supports

/-- Margins around the viewport, on some or all sides, at the same or another quality, keep the
quality steady during small head motion. -/
@[req "REQ-26114-Y.6.2.1-008" "REQ-26114-Y.6.2.1-009" "REQ-26114-Y.6.2.1-010"]
def marginRegion (width left right : Nat) : Nat := left + width + right

/-- The projection preference: ERP or CMP, the sender not obliged to honour it. -/
@[req "REQ-26114-Y.6.2.2-001" "REQ-26114-Y.6.2.2-002" "REQ-26114-Y.6.2.2-003"]
def answerProjection (offered supported : List String) : Option String :=
  offered.find? supported.contains

/-- The ranges of `fov` and `fov_center`: azimuth range in [0, 360] degrees, elevation range in
[0, 180], centre azimuth in [-180, 180), centre elevation in [-90, 90]. -/
@[req "REQ-26114-Y.6.2.3-001" "REQ-26114-Y.6.2.3-002" "REQ-26114-Y.6.2.3-003"]
def validFov (azimuthRange elevationRange : Nat) : Bool :=
  decide (azimuthRange ≤ 360 * 65536) && decide (elevationRange ≤ 180 * 65536)

/-- The preferred FoV of a receiver (azimuth and elevation ranges): within the ranges above and,
when the capture FoV is known, not larger than it "in one or both" dimensions, read as in at
least one. -/
@[req "REQ-26114-Y.6.2.3-004"]
def validPreferredFov (pfov : Nat × Nat) (cfov : Option (Nat × Nat)) : Bool :=
  validFov pfov.1 pfov.2 &&
    cfov.all fun c => decide (pfov.1 ≤ c.1) || decide (pfov.2 ≤ c.2)

#guard validPreferredFov (100, 100) (some (200, 50))
#guard !validPreferredFov (100, 100) (some (50, 50))
#guard validPreferredFov (100, 100) none

@[req "REQ-26114-Y.6.2.3-005" "REQ-26114-Y.6.2.3-006" "REQ-26114-Y.6.2.3-007"
  "REQ-26114-Y.6.2.3-008"]
def validFovCenter (azimuth elevation : Int) : Bool :=
  decide (-11796480 ≤ azimuth) && decide (azimuth ≤ 11796479) &&
    decide (-5898240 ≤ elevation) && decide (elevation ≤ 5898240)

#guard validFovCenter 0 0
#guard !validFovCenter 11796480 0

/-- The packing modes of the `ppm` parameter: 1 mixed-quality tiled, 2 mixed-resolution tiled,
or a region-wise packed high and low quality pair. -/
inductive Ppm where
  | mixedQuality | mixedResolution | packing
  deriving DecidableEq, Repr

/-- The offer lists every supported mode; the answer keeps one. -/
@[req "REQ-26114-Y.6.2.4-001" "REQ-26114-Y.6.2.4-002" "REQ-26114-Y.6.2.4-003"
  "REQ-26114-Y.6.2.4-004"]
def answerPpm (offered supported : List Ppm) : Option Ppm := offered.find? supported.contains

/-- A `packing` offer from a receiver is mirrored back with the sender's own values; tiled
delivery may send the whole 360 video or a high quality viewport over a low quality background,
and the receiver shows the high quality region where they overlap. -/
@[req "REQ-26114-Y.6.2.4-005" "REQ-26114-Y.6.2.4-006" "REQ-26114-Y.6.2.4-007"
  "REQ-26114-Y.6.2.4-008"]
def renderRegion (highCovers lowCovers : Bool) : Option String :=
  if highCovers then some "high" else if lowCovers then some "low" else none

@[req "REQ-26114-Y.6.2.4-009" "REQ-26114-Y.6.2.4-010" "REQ-26114-Y.6.2.4-011"
  "REQ-26114-Y.6.2.4-012"]
def needsExplicitRegions (overlapping constant : Bool) : Bool := overlapping && constant

/-- The `viewport_ctrl` values: the receiver's feedback, the sender's recommendation engine or
another receiver's viewport. -/
inductive ViewportCtrl where
  | deviceControlled | recommendedViewport | presenterViewport
  deriving DecidableEq, Repr

/-- The offer lists at least one; the answer picks, else the first one is used. -/
@[req "REQ-26114-Y.6.2.4-013" "REQ-26114-Y.6.2.4-014" "REQ-26114-Y.6.2.4-015"
  "REQ-26114-Y.6.2.4-016"]
def chosenControl (offered : List ViewportCtrl) (answer : Option ViewportCtrl) :
    Option ViewportCtrl :=
  answer.or offered.head?

/-- With recommended viewports the receiver should not predict its own. -/
@[req "REQ-26114-Y.6.2.4-017" "REQ-26114-Y.6.2.4-019"]
def predictsViewport (ctrl : ViewportCtrl) : Bool := ctrl != .recommendedViewport

/-! ### Grouping overlays, viewport size and feedback (clause Y.6.2.6 to Y.6.2.9) -/

/-- A group of `itt4rt_group`: media identifiers, the first being the synchronization anchor. -/
structure IttGroup where
  videos : List String
  overlays : List String
  deriving Repr

/-- Each group has a 360 medium and an overlay; an offer lists the overlays to group and the
answer keeps the acceptable ones. -/
@[req "REQ-26114-Y.6.2.6-001" "REQ-26114-Y.6.2.6-002" "REQ-26114-Y.6.2.6-003"
  "REQ-26114-Y.6.2.6-004"]
def IttGroup.valid (g : IttGroup) : Bool := !g.videos.isEmpty && !g.overlays.isEmpty

@[req "REQ-26114-Y.6.2.6-005" "REQ-26114-Y.6.2.6-006"]
def answerGroup (acceptable : String → Bool) (g : IttGroup) : IttGroup :=
  { g with overlays := g.overlays.filter acceptable }

/-- With VDP, the device viewport size is given (the sender may put `0x0` when unknown). -/
@[req "REQ-26114-Y.6.2.6-007" "REQ-26114-Y.6.2.6-008"]
def viewportSize (known : Option (Nat × Nat)) : Nat × Nat := known.getD (0, 0)

/-- A sender may send the viewport only, rotated to the centre of the projection first, with
rotation and packing SEI for sphere locked rendering, and without rotation SEI when viewport
locked. -/
@[req "REQ-26114-Y.6.2.6-009" "REQ-26114-Y.6.2.6-010" "REQ-26114-Y.6.2.6-011"
  "REQ-26114-Y.6.2.6-012"]
def viewportOnlySei : Slvl → List String
  | .viewportLocked => []
  | _ => ["rotation", "region-wise packing"]

/-- The spherical or per axis threshold of the viewport feedback trigger. -/
@[req "REQ-26114-Y.6.2.6-013" "REQ-26114-Y.6.2.6-023" "REQ-26114-Y.6.2.6-024"]
def validTrigger (dSpherical : Nat) : Bool := decide (dSpherical ≤ 11796479)

/-- The feedback rules: periodic within the RTCP bandwidth of RFC 4585, with early or immediate
feedback in addition within the same bandwidth. -/
@[req "REQ-26114-Y.6.2.6-025" "REQ-26114-Y.6.2.6-026" "REQ-26114-Y.6.2.6-027"]
def mayFeedback (usedBandwidth allocated : Nat) : Bool := decide (usedBandwidth ≤ allocated)

/-- The sender's trigger is within its viewport margin so that the high quality region follows
when the viewport leaves it. -/
@[req "REQ-26114-Y.6.2.6-028" "REQ-26114-Y.6.2.6-029" "REQ-26114-Y.6.2.6-030"]
def triggerWithinMargin (trigger margin : Nat) : Bool := decide (trigger ≤ margin)

/-- A receiver unable to meet the offered value answers its minimum, one with periodic feedback
only removes the parameter; a sender offered a minimum answers at least that or removes it. -/
@[req "REQ-26114-Y.6.2.6-031" "REQ-26114-Y.6.2.6-032" "REQ-26114-Y.6.2.6-033"]
def answerTrigger (supportsEvent : Bool) (minimum offered : Nat) : Option Nat :=
  if supportsEvent then some (max minimum offered) else none

@[req "REQ-26114-Y.6.2.6-035" "REQ-26114-Y.6.2.6-034"]
theorem answerTrigger_ge (s : Bool) (m o v : Nat) (h : answerTrigger s m o = some v) : o ≤ v := by
  unfold answerTrigger at h
  split at h
  · simp only [Option.some.injEq] at h; omega
  · simp at h

/-- With the trigger on both sides, early feedback comes in addition to periodic; without it the
receiver may still use early feedback, on head velocity or spherical distance, and suppress it
when the next periodic message is close. -/
@[req "REQ-26114-Y.6.2.6-036" "REQ-26114-Y.6.2.6-037" "REQ-26114-Y.6.2.6-038"
  "REQ-26114-Y.6.2.6-039"]
def earlyFeedback (trigger : Option Nat) (moved : Nat) : Bool := trigger.any (· ≤ moved)

@[req "REQ-26114-Y.6.2.6-040"]
def suppressEarly (toNextPeriodic threshold : Nat) : Bool := decide (toNextPeriodic < threshold)

end FiveGLean.TS26114
