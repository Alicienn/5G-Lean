/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 26.114 clauses Y.7 and Y.9: viewport feedback and audio mixing gain

The FCI of the RTCP `Viewport` message and the RTP header extension of the recommended mixing
gain, both as byte codecs with round-trip theorems. Angles are in units of 2⁻¹⁶ degrees.
-/

namespace FiveGLean.TS26114

open FiveGLean.Spec

/-! ## Viewport feedback (clause Y.7) -/

/-- The five values of a requested viewport. -/
structure Viewport where
  azimuth : Int32
  elevation : Int32
  tilt : Int32
  azimuthRange : UInt32
  elevationRange : UInt32
  deriving DecidableEq, Repr

/-- The ranges of the parameters: azimuth and tilt in [-180, 180), elevation in [-90, 90], the
view ranges in [0, 180] degrees. -/
@[req "REQ-26114-Y.7.2-008"]
def Viewport.valid (v : Viewport) : Bool :=
  decide (-180 * 65536 ≤ v.azimuth.toInt) && decide (v.azimuth.toInt ≤ 180 * 65536 - 1) &&
  decide (-90 * 65536 ≤ v.elevation.toInt) && decide (v.elevation.toInt ≤ 90 * 65536) &&
  decide (-180 * 65536 ≤ v.tilt.toInt) && decide (v.tilt.toInt ≤ 180 * 65536 - 1) &&
  decide (v.azimuthRange.toNat ≤ 180 * 65536) && decide (v.elevationRange.toNat ≤ 180 * 65536)

/-- The message is a payload specific feedback message; its FMT value is assigned by IANA. -/
@[req "REQ-26114-Y.7.2-002" "REQ-26114-Y.7.2-003" "REQ-26114-Y.7.2-001"]
def viewportPayloadType : Nat := 206

/-- Both early and immediate feedback may carry it. -/
@[req "REQ-26114-Y.7.2-004"]
def viewportTimings : List String := ["immediate", "early"]

/-- Four bytes, most significant first. -/
def be32 (v : UInt32) : List UInt8 :=
  [(v >>> 24).toUInt8, (v >>> 16).toUInt8, (v >>> 8).toUInt8, v.toUInt8]

def un32 (a b c d : UInt8) : UInt32 :=
  a.toUInt32 <<< 24 ||| b.toUInt32 <<< 16 ||| c.toUInt32 <<< 8 ||| d.toUInt32

theorem un32_be32 (v : UInt32) :
    un32 (v >>> 24).toUInt8 (v >>> 16).toUInt8 (v >>> 8).toUInt8 v.toUInt8 = v := by
  apply UInt32.toBitVec_inj.mp
  have h : ∀ w : BitVec 32,
      ((w >>> 24).setWidth 8).setWidth 32 <<< 24 ||| ((w >>> 16).setWidth 8).setWidth 32 <<< 16 |||
        ((w >>> 8).setWidth 8).setWidth 32 <<< 8 ||| (w.setWidth 8).setWidth 32 = w := by
    intro w
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight]
    by_cases h1 : i < 8
    · simp [h1, hi, show i < 24 by omega, show i < 16 by omega]
    · by_cases h2 : i < 16
      · simp [h1, h2, hi, show i < 24 by omega, show i - 8 < 8 by omega,
          show 8 + (i - 8) = i by omega, show i - 8 < 32 by omega]
      · by_cases h3 : i < 24
        · simp [h1, h2, h3, hi, show ¬ i - 8 < 8 by omega, show i - 16 < 8 by omega,
            show 16 + (i - 16) = i by omega, show i - 16 < 32 by omega]
        · simp [h1, h2, h3, hi, show ¬ i - 8 < 8 by omega, show ¬ i - 16 < 8 by omega,
            show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega,
            show i - 24 < 32 by omega]
  have m (x : BitVec 32) : x % 256#32 = (x.setWidth 8).setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    simp
    omega
  have h' := h v.toBitVec
  simp only [← m] at h'
  simpa [un32] using h'

/-- The FCI: the five values in four bytes each, exactly one viewport. -/
@[req "REQ-26114-Y.7.2-005" "REQ-26114-Y.7.2-006" "REQ-26114-Y.7.2-007"
  "REQ-26114-Y.7.2-009"]
def encodeViewport (v : Viewport) : List UInt8 :=
  be32 v.azimuth.toUInt32 ++ be32 v.elevation.toUInt32 ++ be32 v.tilt.toUInt32 ++
    be32 v.azimuthRange ++ be32 v.elevationRange

def decodeViewport : List UInt8 → Option Viewport
  | [a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, c2, c3, d0, d1, d2, d3, e0, e1, e2, e3] =>
    some ⟨(un32 a0 a1 a2 a3).toInt32, (un32 b0 b1 b2 b3).toInt32, (un32 c0 c1 c2 c3).toInt32,
      un32 d0 d1 d2 d3, un32 e0 e1 e2 e3⟩
  | _ => none

@[req "REQ-26114-Y.7.2-010"]
theorem decodeViewport_encodeViewport (v : Viewport) :
    decodeViewport (encodeViewport v) = some v := by
  cases v
  simp [encodeViewport, decodeViewport, be32, un32_be32]

/-! ## Recommended audio mixing gain (clause Y.9) -/

/-- The URI of the header extension. -/
def mixingGainUri : String := "urn:3gpp:audio-mixing-gain"

/-- One-byte header format: the local identifier, length 0, then the gain in dB, a signed
integer from -127 to 0, -128 muting the channel. -/
@[req "REQ-26114-Y.9.1-001"]
def encodeGain (id : BitVec 4) (gain : Int8) : List UInt8 :=
  [UInt8.ofBitVec (id ++ 0#4), gain.toUInt8]

/-- The receiver ignores positive values other than 0, whose meaning is undefined. -/
inductive Gain where
  | decibels (value : Int)
  | mute
  deriving DecidableEq, Repr

@[req "REQ-26114-Y.9.1-002"]
def interpretGain (g : Int8) : Option Gain :=
  if 0 < g.toInt then none
  else if g.toInt = -128 then some .mute
  else some (.decibels g.toInt)

#guard interpretGain 5 == none
#guard interpretGain (-128) == some .mute
#guard interpretGain (-3) == some (.decibels (-3))

def decodeGain : List UInt8 → Option (BitVec 4 × Int8)
  | [h, g] =>
    if h.toBitVec.extractLsb' 0 4 = 0 then some (h.toBitVec.extractLsb' 4 4, g.toInt8) else none
  | _ => none

theorem decodeGain_encodeGain (id : BitVec 4) (g : Int8) :
    decodeGain (encodeGain id g) = some (id, g) := by
  have lo : (id ++ 0#4).extractLsb' 0 4 = 0#4 := BitVec.extractLsb'_append_eq_right
  have hi : (id ++ 0#4).extractLsb' 4 4 = id := BitVec.extractLsb'_append_eq_left
  simp [encodeGain, decodeGain, lo, hi]

/-- The sender may recommend gains for its audio sources, update them during the session and
repeat the extension over several packets according to the loss probability; the receiver may
or may not apply them. -/
@[req "REQ-26114-Y.9-001" "REQ-26114-Y.9-002" "REQ-26114-Y.9-003" "REQ-26114-Y.9-004"]
def applyGains (use : Bool) (recommended : List Int) (levels : List Int) : List Int :=
  if use then levels.zipWith (· + ·) recommended else levels

@[req "REQ-26114-Y.9.1-003" "REQ-26114-Y.9.1-004"]
def repetitions (lossPercent : Nat) : Nat := 1 + lossPercent / 10

end FiveGLean.TS26114
