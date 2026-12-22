/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS26114.Sdp

/-!
# TS 26.114 clauses 5.2.2 to 5.2.4: video, real-time text and still images

Video levels are numbers that increase with capability (`12` is H.264 level 1.2, `31` is
level 3.1, `40` is level 4.0).
-/

namespace FiveGLean.TS26114

open FiveGLean.Spec

/-! ## Codec support and levels (clause 5.2.2) -/

/-- The highest level a client implements for each video codec. -/
structure VideoCaps where
  constrained : Bool
  cbp : Option Nat
  chp : Option Nat
  hevc : Option Nat
  deriving DecidableEq, Repr

def atLeast (o : Option Nat) (l : Nat) : Bool := o.any (l ≤ ·)

/-- Supporting a level supports all lower levels. -/
@[req "REQ-26114-5.2.2-025"]
def supportsLevel (maxLevel : Option Nat) (level : Nat) : Bool := atLeast maxLevel level

theorem supportsLevel_mono (m : Option Nat) (l l' : Nat) (h : l' ≤ l)
    (hs : supportsLevel m l = true) : supportsLevel m l' = true := by
  cases m with
  | none => simp [supportsLevel, atLeast] at hs
  | some x =>
    simp only [supportsLevel, atLeast, Option.any_some, decide_eq_true_eq] at hs ⊢
    omega

/-- H.264 CBP level 1.2 is mandatory; H.265 Main level 3.1 is mandatory except for a
constrained terminal. -/
@[req "REQ-26114-5.2.2-001" "REQ-26114-5.2.2-002" "REQ-26114-5.2.2-003"
  "REQ-26114-5.2.2-004"]
def videoConforms (c : VideoCaps) : Bool :=
  atLeast c.cbp 12 && (c.constrained || atLeast c.hevc 31)

/-- The recommended support, as a list of advisories. -/
@[req "REQ-26114-5.2.2-005" "REQ-26114-5.2.2-006" "REQ-26114-5.2.2-007"
  "REQ-26114-5.2.2-004"]
def videoAdvice (c : VideoCaps) : List Codec :=
  (if atLeast c.chp 40 then [] else [Codec.h264Chp]) ++
    (if atLeast c.hevc (if c.constrained then 31 else 40) then [] else [Codec.h265Main])

/-! ## Offers and level negotiation -/

/-- One video format of an offer. -/
structure VideoFormat where
  codec : Codec
  level : Nat
  deriving DecidableEq, Repr

def offers (l : List VideoFormat) (c : Codec) (lv : Nat) : Bool :=
  l.any fun f => f.codec == c && lv ≤ f.level

/-- A video offer contains H.264 CBP at level 1.2 or higher. -/
@[req "REQ-26114-5.2.2-022"]
def videoOfferValid (l : List VideoFormat) : Bool := offers l .h264Cbp 12

/-- Backwards compatibility: CHP level 3.1 support should come with a CBP level 3.1 offer. -/
@[req "REQ-26114-5.2.2-008"]
def chpOfferAdvice (c : VideoCaps) (l : List VideoFormat) : Bool :=
  !atLeast c.chp 31 || offers l .h264Cbp 31

/-- H.265 Main level 3.1 is normally preferred, that is, listed first. -/
@[req "REQ-26114-5.2.2-023"]
def preferHevc (l : List VideoFormat) : List VideoFormat :=
  l.filter (·.codec == .h265Main) ++ l.filter (·.codec != .h265Main)

theorem preferHevc_head (l : List VideoFormat) (f : VideoFormat) (hf : f ∈ l)
    (hc : f.codec = .h265Main) :
    ∃ g, (preferHevc l).head? = some g ∧ g.codec = .h265Main := by
  have hne : f ∈ l.filter (·.codec == .h265Main) := by simp [hf, hc]
  cases h : l.filter (·.codec == .h265Main) with
  | nil => simp [h] at hne
  | cons g gs =>
    refine ⟨g, by simp [preferHevc, h], ?_⟩
    have : g ∈ l.filter (·.codec == .h265Main) := by simp [h]
    simpa using (List.mem_filter.mp this).2

/-- The level used after negotiation: the answerer may go below the offered level. -/
@[req "REQ-26114-5.2.2-020" "REQ-26114-5.2.2-021" "REQ-26114-5.2.2-024"]
def negotiatedLevel (offered local_ : Nat) : Nat := min offered local_

theorem negotiatedLevel_le (o l : Nat) : negotiatedLevel o l ≤ o ∧ negotiatedLevel o l ≤ l :=
  ⟨Nat.min_le_left .., Nat.min_le_right ..⟩

/-! ## Bitstream constraints (clauses 5.2.2 and 5.2.4) -/

/-- The H.264 sequence parameter set fields constrained here. -/
structure H264Sps where
  hasVui : Bool
  numReorderFrames : Option Nat
  deriving DecidableEq, Repr

/-- No output timing conformance is required; VUI with `num_reorder_frames = 0` is. -/
@[req "REQ-26114-5.2.2-009" "REQ-26114-5.2.2-010"]
def h264SpsValid (s : H264Sps) : Bool := s.hasVui && s.numReorderFrames == some 0

/-- The H.265 profile and reordering fields constrained here. -/
structure HevcFlags where
  progressive : Bool
  interlaced : Bool
  nonPacked : Bool
  frameOnly : Bool
  maxNumReorderPics : List Nat
  hasVps : Bool
  deriving DecidableEq, Repr

/-- The four `general_*` flags shared by video and still images. -/
@[req "REQ-26114-5.2.4-002"]
def hevcSourceFlags (f : HevcFlags) : Bool :=
  f.progressive && !f.interlaced && f.nonPacked && f.frameOnly

@[req "REQ-26114-5.2.2-011" "REQ-26114-5.2.2-012"]
def hevcVideoValid (f : HevcFlags) : Bool :=
  hevcSourceFlags f && f.maxNumReorderPics.all (· == 0) && f.hasVps

/-- Still image support means HEVC images that satisfy the HEVC bitstream requirements. -/
@[req "REQ-26114-5.2.4-001"]
def stillImageSupport (c : VideoCaps) : Bool := c.hevc.isSome

/-! ## Parameter sets in the RTP stream -/

/-- A transmission of one version of a parameter set. -/
structure PsTx where
  timeMs : Nat
  ssrc : Nat
  version : Nat
  /-- Copies of the set inside the RTP packet. -/
  copies : Nat
  deriving DecidableEq, Repr

/-- The transmissions of a version by a source. -/
def psOf (log : List PsTx) (ssrc v : Nat) : List PsTx :=
  log.filter fun t => t.ssrc == ssrc && t.version == v

/-- A version used by video data at `useMs` was sent by that source before. The initial sets
and the sets of a changed encoding are both covered. -/
@[req "REQ-26114-5.2.2-013" "REQ-26114-5.2.2-014"]
def sentBeforeUse (log : List PsTx) (ssrc v useMs : Nat) : Bool :=
  (psOf log ssrc v).any (fun t => t.timeMs ≤ useMs)

/-- Gaps between successive transmissions of at most `g` ms. -/
def gapsWithin (g : Nat) : List PsTx → Bool
  | a :: b :: rest => b.timeMs - a.timeMs ≤ g && gapsWithin g (b :: rest)
  | _ => true

/-- The first transmission of a new version is repeated: at least 3 packets, one copy each,
at most 0.5 s apart. -/
@[req "REQ-26114-5.2.2-015"]
def repeatedAtStart (log : List PsTx) (ssrc v : Nat) : Bool :=
  let l := (psOf log ssrc v).take 3
  l.length == 3 && l.all (·.copies == 1) && gapsWithin 500 l

/-- The answer to a Full Intra Request carries one copy of each active set. -/
@[req "REQ-26114-5.2.2-016"]
def firResponse (active : List Nat) (nowMs ssrc : Nat) : List PsTx :=
  active.map fun v => { timeMs := nowMs, ssrc, version := v, copies := 1 }

theorem firResponse_sends (active : List Nat) (now ssrc v : Nat) (h : v ∈ active) :
    sentBeforeUse (firResponse active now ssrc) ssrc v now = true := by
  simp only [sentBeforeUse, psOf, firResponse, List.any_eq_true, List.mem_filter,
    List.mem_map, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
  exact ⟨_, ⟨⟨v, h, rfl⟩, rfl, rfl⟩, Nat.le_refl _⟩

/-! ## Decoder start-up -/

/-- What the decoder sees in each access unit, in decoding order. -/
inductive AccessUnit where
  | irap | recoveryPoint | other
  deriving DecidableEq, Repr

def AccessUnit.isEntry : AccessUnit → Bool
  | .irap | .recoveryPoint => true
  | .other => false

/-- Where decoding starts: at once, or at the latest at the next IDR/IRAP or recovery point.
`immediate` is the implementation's choice. -/
@[req "REQ-26114-5.2.2-017"]
def decodeStart (immediate : Bool) (s : List AccessUnit) : Nat :=
  if immediate then 0 else s.findIdx AccessUnit.isEntry

theorem decodeStart_le_entry (imm : Bool) (s : List AccessUnit) :
    decodeStart imm s ≤ s.findIdx AccessUnit.isEntry := by
  unfold decodeStart; split <;> omega

/-- A stream decoded from a non-entry unit goes through the same decoding function as any
valid stream; `missingRefs` records that some references are not in the picture buffer. -/
structure Decoded (α : Type) where
  pictures : α
  missingRefs : Bool

@[req "REQ-26114-5.2.2-018" "REQ-26114-5.2.2-019"]
def decodeFrom {α : Type} (decode : List AccessUnit → α) (s : List AccessUnit) : Decoded α :=
  { pictures := decode s
    missingRefs := !(s.head?.any AccessUnit.isEntry) }

/-! ## Real-time text (clause 5.2.3) -/

/-- Latin-1 characters must be supported; other scripts are a matter of the region. -/
@[req "REQ-26114-5.2.3-001" "REQ-26114-5.2.3-002" "REQ-26114-5.2.3-003"]
def textRepertoireValid (supports : Char → Bool) : Bool :=
  (List.range 256).all fun n => supports (Char.ofNat n)

/-- A presentation buffer holding the last `capacity` characters, newest first. -/
structure TextBuffer where
  capacity : Nat
  chars : List Char := []
  deriving DecidableEq, Repr

/-- At least 800 characters are kept. -/
@[req "REQ-26114-5.2.3-004"]
def TextBuffer.valid (b : TextBuffer) : Bool := 800 ≤ b.capacity

def backspace : Char := Char.ofNat 8

/-- Appends a character; a backspace erases the last one, also from the display. -/
def TextBuffer.receive (b : TextBuffer) (c : Char) : TextBuffer :=
  if c = backspace then { b with chars := b.chars.tail }
  else { b with chars := (c :: b.chars).take b.capacity }

theorem TextBuffer.receive_length_le (b : TextBuffer) (c : Char)
    (h : b.chars.length ≤ b.capacity) : (b.receive c).chars.length ≤ b.capacity := by
  unfold TextBuffer.receive
  split
  · simp; omega
  · simp; omega

/-- Every character of the buffer can be erased. -/
theorem TextBuffer.erase_all (b : TextBuffer) :
    ((List.replicate b.chars.length backspace).foldl TextBuffer.receive b).chars = [] := by
  generalize h : b.chars.length = n
  induction n generalizing b with
  | zero => simpa using h
  | succ k ih =>
    rw [List.replicate_succ, List.foldl_cons]
    refine ih _ ?_
    simp [TextBuffer.receive, h]

end FiveGLean.TS26114
