/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.Core.Bytes

/-!
# TS 23.040 annex E: bitmaps, animations and the data format delivery request

Pictures are a continuous sequence of bits, the most significant bit of an octet being the
leftmost pixel, with fill bits only in the last octet. Each frame of an animation starts on
an octet boundary. The data format delivery request is a bit field, least significant bit
first, one bit per extended object format.
-/

namespace FiveGLean.TS23040.AnnexE

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.Spec

/-! ## Packing bits, most significant bit first -/

/-- The eight bits of an octet, leftmost pixel first. -/
def octetBits (b : UInt8) : List Bool :=
  (List.range 8).map fun i => b.toNat / 2 ^ (7 - i) % 2 == 1

/-- An octet from at most eight bits, the missing ones being zero. -/
def bitsOctet (l : List Bool) : UInt8 :=
  UInt8.ofNat ((l ++ List.replicate (8 - l.length) false).foldl
    (fun acc b => 2 * acc + b.toNat) 0)

private theorem octetBits_bitsOctet_full (a b c d e f g h : Bool) :
    octetBits (bitsOctet [a, b, c, d, e, f, g, h]) = [a, b, c, d, e, f, g, h] := by
  revert a b c d e f g h
  decide

theorem octetBits_bitsOctet {l : List Bool} (h : l.length ≤ 8) :
    octetBits (bitsOctet l) = l ++ List.replicate (8 - l.length) false := by
  have hq : (l ++ List.replicate (8 - l.length) false).length = 8 := by
    simp only [List.length_append, List.length_replicate]; omega
  have e : bitsOctet l = bitsOctet (l ++ List.replicate (8 - l.length) false) := by
    unfold bitsOctet
    rw [hq, Nat.sub_self, List.replicate_zero, List.append_nil]
  rw [e]
  match l ++ List.replicate (8 - l.length) false, hq with
  | [a, b, c, d, e, f, g, h], _ => exact octetBits_bitsOctet_full a b c d e f g h

/-- Packs pixels into octets. -/
def packBits : List Bool → Bytes
  | [] => []
  | b :: l => bitsOctet ((b :: l).take 8) :: packBits ((b :: l).drop 8)
  termination_by l => l.length
  decreasing_by simp only [List.length_drop, List.length_cons]; omega

/-- Reads `n` pixels back; the fill bits of the last octet are ignored. -/
def unpackBits (n : Nat) (bs : Bytes) : List Bool := (bs.flatMap octetBits).take n

theorem flatMap_packBits (l : List Bool) :
    ∃ fill, (packBits l).flatMap octetBits = l ++ fill := by
  induction l using packBits.induct with
  | case1 => exact ⟨[], by simp [packBits]⟩
  | case2 b l ih =>
    obtain ⟨fill, ih⟩ := ih
    rw [packBits, List.flatMap_cons, ih,
      octetBits_bitsOctet (by simp only [List.length_take]; omega)]
    by_cases h : 8 ≤ (b :: l).length
    · refine ⟨fill, ?_⟩
      have h8 : ((b :: l).take 8).length = 8 := by simp only [List.length_take]; omega
      rw [h8, Nat.sub_self, List.replicate_zero, List.append_nil, ← List.append_assoc,
        List.take_append_drop]
    · have hd : (b :: l).drop 8 = [] := List.drop_of_length_le (by omega)
      have ht : (b :: l).take 8 = b :: l := List.take_of_length_le (by omega)
      rw [hd, ht, List.nil_append, List.append_assoc]
      exact ⟨_, rfl⟩

/-- Rows are not padded, only the last octet is: all the pixels come back. -/
@[req "REQ-23040-E.3-003" "REQ-23040-E.3-004" "REQ-23040-E.4-003" "REQ-23040-E.5-003"]
theorem unpackBits_packBits (l : List Bool) : unpackBits l.length (packBits l) = l := by
  obtain ⟨fill, h⟩ := flatMap_packBits l
  rw [unpackBits, h, List.take_left]

theorem length_packBits (l : List Bool) : (packBits l).length = (l.length + 7) / 8 := by
  induction l using packBits.induct with
  | case1 => simp [packBits]
  | case2 b l ih =>
    rw [packBits, List.length_cons, ih]
    simp only [List.length_drop, List.length_cons]
    omega

/-! ## Grey and colour pixels -/

/-- The two bits of a greyscale pixel: 00 black, 01 dark grey, 10 light grey, 11 white. -/
@[req "REQ-23040-E.4-001" "REQ-23040-E.4-002" "REQ-23040-E.4-004"]
def greyBits (p : Fin 4) : List Bool := [p.val / 2 % 2 == 1, p.val % 2 == 1]

def greyValue : List Bool → Nat
  | [a, b] => 2 * a.toNat + b.toNat
  | _ => 0

theorem greyValue_greyBits (p : Fin 4) : greyValue (greyBits p) = p.val := by
  revert p; decide

/-- The six bits of a colour pixel. -/
@[req "REQ-23040-E.5-001" "REQ-23040-E.5-002" "REQ-23040-E.5-004"]
def colourBits (p : Fin 64) : List Bool :=
  (List.range 6).map fun i => p.val / 2 ^ (5 - i) % 2 == 1

def colourValue (l : List Bool) : Nat := l.foldl (fun acc b => 2 * acc + b.toNat) 0

theorem colourValue_colourBits (p : Fin 64) : colourValue (colourBits p) = p.val := by
  revert p; decide

/-! ## Black and white bitmap and animation -/

/-- A user defined bitmap: width, height in pixels, then the pixels. -/
@[req "REQ-23040-E.3-001" "REQ-23040-E.3-002"]
def bitmap (width height : UInt8) (pixels : List Bool) : Bytes :=
  width :: height :: packBits pixels

/-- Reads a bitmap: the pixel count follows from the dimensions. -/
def ofBitmap : Bytes → Option (UInt8 × UInt8 × List Bool)
  | w :: h :: d =>
    if d.length = (w.toNat * h.toNat + 7) / 8 then
      some (w, h, unpackBits (w.toNat * h.toNat) d)
    else none
  | _ => none

theorem ofBitmap_bitmap {w h : UInt8} {p : List Bool} (hp : p.length = w.toNat * h.toNat) :
    ofBitmap (bitmap w h p) = some (w, h, p) := by
  simp only [bitmap, ofBitmap, length_packBits, hp, ite_true]
  rw [← hp, unpackBits_packBits]

/-- The animation control octet: the delay between frames in tenths of a second, from 1
to 16, in bits 7 to 4, and the number of repetitions (0 unlimited) in bits 3 to 0. -/
@[req "REQ-23040-E.7-001" "REQ-23040-E.7-002" "REQ-23040-E.8-001" "REQ-23040-E.9-001"]
def animationControl (delayTenths : Fin 16) (repetitions : Fin 16) : UInt8 :=
  UInt8.ofNat (16 * delayTenths.val + repetitions.val)

/-- Every frame starts on an octet boundary: each one is packed on its own. -/
@[req "REQ-23040-E.7-003" "REQ-23040-E.8-003" "REQ-23040-E.9-003" "REQ-23040-E.9-002"]
def packFrames (frames : List (List Bool)) : Bytes := frames.flatMap packBits

/-- Reads `count` frames of `size` pixels. -/
def unpackFrames (size : Nat) : Nat → Bytes → List (List Bool)
  | 0, _ => []
  | n + 1, bs =>
    unpackBits size (bs.take ((size + 7) / 8)) :: unpackFrames size n (bs.drop ((size + 7) / 8))

theorem unpackFrames_packFrames {size : Nat} {frames : List (List Bool)}
    (h : ∀ f ∈ frames, f.length = size) :
    unpackFrames size frames.length (packFrames frames) = frames := by
  induction frames with
  | nil => rfl
  | cons f l ih =>
    have hf := h f (List.mem_cons_self ..)
    have hl : (packBits f).length = (size + 7) / 8 := by rw [length_packBits, hf]
    have e : packFrames (f :: l) = packBits f ++ packFrames l := rfl
    have a : unpackBits size (packBits f) = f := hf ▸ unpackBits_packBits f
    rw [List.length_cons, unpackFrames, e, List.take_left' hl, List.drop_left' hl, a,
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-! ## Data format delivery request (annex E.12) -/

/-- An octet from eight support flags, format 0 in bit 0. -/
def supportOctet (supports : Nat → Bool) (count base : Nat) : UInt8 :=
  UInt8.ofNat ((List.range 8).foldl
    (fun acc j => acc + if base + j < count ∧ supports (base + j) then 2 ^ j else 0) 0)

/-- The bit field of the request for the first `count` formats; the unused bits of the last
octet are zero. -/
@[req "REQ-23040-E.12-001" "REQ-23040-E.12-002"]
def formatRequest (supports : Nat → Bool) (count : Nat) : Bytes :=
  (List.range ((count + 7) / 8)).map fun k => supportOctet supports count (8 * k)

/-- Whether the request asks for a format. -/
def requests (bits : Bytes) (format : Nat) : Bool :=
  match bits[format / 8]? with
  | some o => o.toNat / 2 ^ (format % 8) % 2 == 1
  | none => false

end FiveGLean.TS23040.AnnexE
