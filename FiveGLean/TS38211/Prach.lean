/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38211.Sequences
import FiveGLean.TS38211.PrachRoots

/-!
# TS 38.211 clause 6.3.3.1: PRACH preamble sequences

* Table 6.3.3.1-1 and 6.3.3.1-2: preamble formats, `L_RA`, `N_u`, `N_CP` (in `κ`).
* The Zadoff-Chu root `x_u(i) = e^{-jπ u i (i + 1) / L_RA}` and its cyclic shifts
  `x_{u,v}(n) = x_u((n + C_v) mod L_RA)`.
* `N_CS` tables 6.3.3.1-5 to 6.3.3.1-7 (unrestricted, restricted type A and B).
* `d_u`, the restricted set type A shift parameters.

The numeric `N_u` and `N_CP` columns and the equations are not in the converted
text (AMB-3852); they are written from the specification. Restricted set type B is not
modelled.
-/

namespace FiveGLean.TS38211.Prach

open Sequences

/-- Long preamble formats 0 to 3: `(L_RA, Δf_RA in Hz, N_u in κ, N_CP in κ)`. -/
def longFormat : Nat → Option (Nat × Nat × Nat × Nat)
  | 0 => some (839, 1250, 24576, 3168)
  | 1 => some (839, 1250, 2 * 24576, 21024)
  | 2 => some (839, 1250, 4 * 24576, 4688)
  | 3 => some (839, 5000, 4 * 6144, 3168)
  | _ => none

/-- Short preamble formats: `(N_u, N_CP)` in units of `κ · 2^{-μ}`. -/
def shortFormatAB : String → Option (Nat × Nat)
  | "A1" => some (2 * 2048, 288)
  | "A2" => some (4 * 2048, 576)
  | "A3" => some (6 * 2048, 864)
  | "B1" => some (2 * 2048, 216)
  | _ => none

def shortFormatBC : String → Option (Nat × Nat)
  | "B2" => some (4 * 2048, 360)
  | "B3" => some (6 * 2048, 504)
  | "B4" => some (12 * 2048, 936)
  | "C0" => some (2048, 1240)
  | _ => none

def shortFormatC2 : String → Option (Nat × Nat)
  | "C2" => some (4 * 2048, 2048)
  | _ => none

/-- Short formats use `L_RA ∈ {139, 1151, 571}` according to the subcarrier spacing. -/
def shortLengths : List Nat := [139, 1151, 571]

/-- Restricted sets are only supported by the long formats. -/
@[req "REQ-38211-6.3.3.1-038"]
def restrictedSupported (long : Bool) : Bool := long

/-- Zadoff-Chu root sequence: `x_u(i) = e^{-jπ u i (i + 1) / L_RA}`. -/
def zcRoot (L u i : Nat) : Ph := ⟨-((u : Int) * i * (i + 1)), L⟩

/-- Cyclic shifted sequence `x_{u,v}(n) = x_u((n + C_v) mod L_RA)`. -/
def preambleSeq (L u cv n : Nat) : Ph := zcRoot L u ((n + cv) % L)

/-- Unrestricted sets: `C_v = v · N_CS` (and `0` when `N_CS = 0`). -/
def cyclicShiftUnrestricted (nCs v : Nat) : Nat := v * nCs

/-- Number of cyclic shifts per root sequence: `⌊L_RA / N_CS⌋`, or 1 when `N_CS = 0`. -/
def shiftsPerRoot (L nCs : Nat) : Nat := if nCs = 0 then 1 else L / nCs

/-- Number of root sequences needed for 64 preambles. -/
@[req "REQ-38211-6.3.3.1-016"]
def rootsNeeded (L nCs : Nat) : Nat := (64 + shiftsPerRoot L nCs - 1) / shiftsPerRoot L nCs

/-- Logical root index and sequence number: the order is cyclic in the table length. -/
def logicalToU (L i : Nat) : Option Nat :=
  let n := (PrachRoots.rootSeq L 0).isSome
  if n then PrachRoots.rootSeq L (i % (L - 1)) else none

/-- Zadoff-Chu terms repeat with period `L_RA`; the unit magnitude is by construction. -/
theorem zcRoot_periodic (L u i : Nat) (hodd : L % 2 = 1) :
    (zcRoot L u (i + L)).eqv (zcRoot L u i) = true := by
  have := zcTerm_periodic (u : Int) L hodd i
  unfold zcRoot
  unfold zcTerm at this
  simpa [Ph.eqv, Int.neg_mul, Int.mul_assoc] using this

/-- A preamble with shift `C_v = 0` is the root sequence. -/
theorem preambleSeq_zero (L u n : Nat) (hn : n < L) : preambleSeq L u 0 n = zcRoot L u n := by
  simp [preambleSeq, Nat.mod_eq_of_lt hn]

/-- `N_CS` for `zeroCorrelationZoneConfig` 0 to 15 and `L_RA = 839` with
`Δf_RA = 1.25 kHz`: (unrestricted, type A, type B). -/
@[req "REQ-38211-6.3.3.1-207" "REQ-38211-6.3.3.1-208"]
def nCsTable5 : List (Nat × Option Nat × Option Nat) := [
  (0, some 15, some 15),
  (13, some 18, some 18),
  (15, some 22, some 22),
  (18, some 26, some 26),
  (22, some 32, some 32),
  (26, some 38, some 38),
  (32, some 46, some 46),
  (38, some 55, some 55),
  (46, some 68, some 68),
  (59, some 82, some 82),
  (76, some 100, some 100),
  (93, some 128, some 118),
  (119, some 158, some 137),
  (167, some 202, none),
  (279, some 237, none),
  (419, none, none)
]

/-- Same for `Δf_RA = 5 kHz`. -/
@[req "REQ-38211-6.3.3.1-207" "REQ-38211-6.3.3.1-208"]
def nCsTable6 : List (Nat × Option Nat × Option Nat) := [
  (0, some 36, some 36),
  (13, some 57, some 57),
  (26, some 72, some 60),
  (33, some 81, some 63),
  (38, some 89, some 65),
  (41, some 94, some 68),
  (49, some 103, some 71),
  (55, some 112, some 77),
  (64, some 121, some 81),
  (76, some 132, some 85),
  (93, some 137, some 97),
  (119, some 152, some 109),
  (139, some 173, some 122),
  (209, some 195, some 137),
  (279, some 216, none),
  (419, some 237, none)
]

/-- Table 6.3.3.1-7: `N_CS` for the short formats, by `L_RA` (139, 571, 1151). -/
def nCsTable7 : List (Nat × Nat × Nat) := [
  (0, 0, 0),
  (2, 8, 17),
  (4, 10, 21),
  (6, 12, 25),
  (8, 15, 30),
  (10, 17, 35),
  (12, 21, 44),
  (13, 25, 52),
  (15, 31, 63),
  (17, 40, 82),
  (19, 51, 104),
  (23, 63, 127),
  (27, 81, 164),
  (34, 114, 230),
  (46, 190, 383),
  (69, 285, 575)
]

/-- `N_CS` for a configuration index (unrestricted set, long formats). -/
def nCsLong (fiveKHz : Bool) (cfg : Nat) : Option Nat :=
  ((if fiveKHz then nCsTable6 else nCsTable5)[cfg]?).map (·.1)

theorem nCs_tables_len : nCsTable5.length = 16 ∧ nCsTable6.length = 16 ∧ nCsTable7.length = 16 := by decide

/-- `N_CS` grows with the configuration index (a larger zone, fewer shifts). -/
theorem nCs_mono5 : ((nCsTable5.map (·.1)).zip (nCsTable5.map (·.1)).tail).all (fun p => p.1 ≤ p.2) = true := by decide
theorem nCs_mono6 : ((nCsTable6.map (·.1)).zip (nCsTable6.map (·.1)).tail).all (fun p => p.1 ≤ p.2) = true := by decide

/-! ## Restricted set type A (6.3.3.1) -/

/-- `d_u`: the cyclic shift of the Zadoff-Chu sequence of root `u` corresponding to a
Doppler shift of one PRACH subcarrier spacing: `p` is the smallest positive integer with
`(p u) mod L = 1`; `d_u = p` if `p < L / 2`, otherwise `L - p`. -/
def dU (L u : Nat) : Nat :=
  match (List.range L).find? (fun p => p ≥ 1 && (p * u) % L == 1) with
  | some p => if p < L - p then p else L - p
  | none => 0

/-- Restricted type A parameters `(n_shift, d_start, n_group, n̄_shift)`. -/
@[req "REQ-38211-6.3.3.1-047"]
def restrictedA (L nCs d : Nat) : Option (Nat × Nat × Nat × Nat) :=
  if nCs ≤ d ∧ 3 * d < L then
    let nShift := d / nCs
    let dStart := 2 * d + nShift * nCs
    let nGroup := L / dStart
    some (nShift, dStart, nGroup, (L - 2 * d - nGroup * dStart) / nCs)
  else if L ≤ 3 * d ∧ 2 * d + nCs ≤ L then
    let nShift := (L - 2 * d) / nCs
    let dStart := L - 2 * d + nShift * nCs
    let nGroup := d / dStart
    some (nShift, dStart, nGroup, min ((d - nGroup * dStart) / nCs) nShift)
  else none

/-- Cyclic shift of restricted set type A: `C_v = d_start ⌊v / n_shift⌋ + (v mod n_shift) N_CS`. -/
def cyclicShiftA (nShift dStart nCs v : Nat) : Nat := dStart * (v / nShift) + (v % nShift) * nCs

/-! ## Tests -/

#guard dU 839 1 == 1
#guard dU 839 2 == 419
#guard (dU 839 129) * 129 % 839 == 1 || (839 - dU 839 129) * 129 % 839 == 1
#guard (restrictedA 839 15 20).isSome
#guard rootsNeeded 839 0 == 64
#guard rootsNeeded 839 13 == 1
#guard longFormat 3 == some (839, 5000, 24576, 3168)
#guard cyclicShiftUnrestricted 13 5 == 65
#guard nCsLong false 15 == some 419
#guard preambleSeq 839 129 0 0 == zcRoot 839 129 0

end FiveGLean.TS38211.Prach
