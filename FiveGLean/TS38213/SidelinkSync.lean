/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.213 clauses 16 and 16.1: sidelink bandwidth part and S-SS/PSBCH blocks

Sub-channels, the S-SS/PSBCH block frequency and slot positions, the slot format carried in
the PSBCH payload, and collisions with sidelink over E-UTRA.
-/

namespace FiveGLean.TS38213.Sidelink

/-! ### Sidelink BWP and resource pool -/

/-- With interlaced RB transmission a RB set has as many sub-channels as interlaces divided
by the interlaces per sub-channel. -/
@[req "REQ-38213-16-005"]
def interlacedSubchannels (interlacesPerRbSet interlacesPerSubchannel : Nat) : Nat :=
  interlacesPerRbSet / interlacesPerSubchannel

/-- Available slots of a resource pool repeat every 10240 ms. -/
@[req "REQ-38213-16-006"]
def resourcePoolPeriodMs : Nat := 10240

/-- SL transmissions are within `length` symbols from the start symbol. -/
@[req "REQ-38213-16-007" "REQ-38213-16-008"]
def slSymbolAllowed (start length s : Nat) : Bool := decide (start ≤ s ∧ s < start + length)

/-- The SL BWP is deactivated when the active UL BWP of the same carrier has a different
numerology. -/
@[req "REQ-38213-16-010" "REQ-38213-16-011"]
def slBwpActive (ulMu slMu : Nat) : Bool := ulMu == slMu

/-! ### S-SS/PSBCH block frequency and time -/

/-- `f_start + k (N_gap + 11) · 12 · 15 kHz · 2^μ`, in kHz: the subcarrier 66 position of a
repeated S-SS/PSBCH block. -/
@[req "REQ-38213-16.1-007" "REQ-38213-16.1-011" "REQ-38213-16.1-012" "REQ-38213-16.1-013"]
def ssbFreqKHz (fStart k nGap mu : Nat) : Nat := fStart + k * (nGap + 11) * 12 * 15 * 2 ^ mu

/-- Adjacent repetitions are `(N_gap + 11)` resource blocks apart. -/
theorem ssbFreqKHz_step (f k g mu : Nat) :
    ssbFreqKHz f (k + 1) g mu = ssbFreqKHz f k g mu + (g + 11) * 12 * 15 * 2 ^ mu := by
  unfold ssbFreqKHz
  simp only [Nat.add_mul, Nat.one_mul]
  omega

/-- The frequency is taken from the anchor value or from the non-anchor list. -/
@[req "REQ-38213-16.1-008" "REQ-38213-16.1-009" "REQ-38213-16.1-010"]
def fStart (anchor : Bool) (absolute : Nat) (nonAnchor : Nat) : Nat :=
  if anchor then absolute else nonAnchor

/-- Slot of S-SS/PSBCH block `i`: `N_offset + (N_interval + 1) i`. -/
@[req "REQ-38213-16.1-023" "REQ-38213-16.1-025" "REQ-38213-16.1-026" "REQ-38213-16.1-027"]
def ssbSlot (offset interval i : Nat) : Nat := offset + (interval + 1) * i

/-- Slot of an additional candidate occasion `j` of block `i`. -/
@[req "REQ-38213-16.1-031" "REQ-38213-16.1-032" "REQ-38213-16.1-033"]
def extraSlot (offset interval gap i j : Nat) : Nat :=
  ssbSlot offset interval i + (gap + 1) * (j + 1)

theorem ssbSlot_strictMono (o n a b : Nat) (h : a < b) : ssbSlot o n a < ssbSlot o n b := by
  unfold ssbSlot
  have h1 : (n + 1) * (a + 1) ≤ (n + 1) * b := Nat.mul_le_mul_left _ h
  rw [Nat.mul_add, Nat.mul_one] at h1
  omega

theorem extraSlot_gt (o n g i j : Nat) : ssbSlot o n i < extraSlot o n g i j := by
  have : 0 < (g + 1) * (j + 1) := Nat.mul_pos (by omega) (by omega)
  unfold extraSlot
  omega

/-- The blocks of one period of 16 frames. -/
@[req "REQ-38213-16.1-021" "REQ-38213-16.1-022"]
def periodSlots16 (nPeriod offset interval : Nat) : List Nat :=
  (List.range nPeriod).map (ssbSlot offset interval)

/-! ### Carrier restrictions -/

/-- In paired spectrum a UL carrier slot is needed, in unpaired spectrum a slot with all
symbols configured UL; without any TDD configuration on a PC5 only spectrum, any slot. -/
@[req "REQ-38213-16.1-034" "REQ-38213-16.1-035" "REQ-38213-16.1-036"]
def ssbSlotAllowed (paired ulCarrierSlot allUlConfigured pc5OnlyUnconfigured : Bool) : Bool :=
  if pc5OnlyUnconfigured then true else if paired then ulCarrierSlot else allUlConfigured

/-! ### PSBCH payload -/

/-- The starting symbol `Y`: `sl-StartingSymbolFirst` when both first and second are
provided, else `sl-StartSymbol`. -/
@[req "REQ-38213-16.1-053"]
def startSymbol (first second : Option Nat) (start : Nat) : Nat :=
  match first, second with
  | some f, some _ => f
  | _, _ => start

/-- `L`: 12 symbols with extended CP, else 14. -/
@[req "REQ-38213-16.1-050"]
def symbolsPerSlot (ecp : Bool) : Nat := if ecp then 12 else 14

/-- Sidelink UL slots of one pattern: `u_slots 2^Δ + ⌊u_sym 2^Δ / L⌋ + I`, where `I` is 1
when the remaining symbols reach `L − Y`. -/
@[req "REQ-38213-16.1-047" "REQ-38213-16.1-051" "REQ-38213-16.1-052" "REQ-38213-16.1-055"]
def uSl (uSlots uSym delta l y : Nat) : Nat :=
  let s := uSym * 2 ^ delta
  uSlots * 2 ^ delta + s / l + (if l - y ≤ s % l then 1 else 0)

/-- Two patterns: the granularity `w` combines them; `pSlots1 = P 2^μ`. -/
@[req "REQ-38213-16.1-048" "REQ-38213-16.1-054"]
def uSlTwo (u1 u2 w pSlots1 : Nat) : Nat := u2 / w * ((pSlots1 + 1 + w - 1) / w) + u1 / w

/-- Both patterns can be read back from the combined value, at granularity `w`. -/
theorem uSlTwo_decode (u1 u2 w p : Nat) (hw : 0 < w) (h : u1 ≤ p) :
    uSlTwo u1 u2 w p / ((p + 1 + w - 1) / w) = u2 / w ∧
      uSlTwo u1 u2 w p % ((p + 1 + w - 1) / w) = u1 / w := by
  have e : (p + 1 + w - 1) / w = p / w + 1 := by
    rw [show p + 1 + w - 1 = p + w by omega, Nat.add_div_right _ hw]
  have h1 : u1 / w < p / w + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right h)
  unfold uSlTwo
  rw [e]
  constructor
  · rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt h1, Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h1]

/-- The 7 least significant bits of `u`, most significant first: `a5 .. a11`. -/
@[req "REQ-38213-16.1-046"]
def lsb7 (u : Nat) : List Bool := (List.range 7).map fun i => u.testBit (6 - i)

/-- The bits `a0 .. a11`: all ones for paired or unconfigured PC5 only spectrum, else the
number of patterns, the period bits and the slots. -/
@[req "REQ-38213-16.1-037" "REQ-38213-16.1-039" "REQ-38213-16.1-041" "REQ-38213-16.1-042"]
def psbchBits (allOnes twoPatterns : Bool) (period : List Bool) (u : Nat) : List Bool :=
  if allOnes then List.replicate 12 true else twoPatterns :: period ++ lsb7 u

theorem psbchBits_length (a t : Bool) (p : List Bool) (u : Nat) (hp : p.length = 4) :
    (psbchBits a t p u).length = 12 := by
  cases a <;> simp [psbchBits, lsb7, hp]

/-! ### Collisions with E-UTRA sidelink -/

/-- The signal or channel with the higher priority, the smaller value, is kept. -/
@[req "REQ-38213-16.1-074" "REQ-38213-16.1-075"]
def keepNr (priorityNr priorityEutra : Nat) : Bool := decide (priorityNr < priorityEutra)

end FiveGLean.TS38213.Sidelink
