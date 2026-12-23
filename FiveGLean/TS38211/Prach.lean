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

The numeric `N_u` and `N_CP` columns are not in the converted text (AMB-3852); they are
written from the specification.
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

/-- The two types of restricted sets. -/
inductive RestrictedType | typeA | typeB
  deriving DecidableEq, Repr

/-- Column "Support for restricted sets" of Tables 6.3.3.1-1 and 6.3.3.1-2: the types of
restricted sets supported by a preamble format. -/
@[req "REQ-38211-6.3.3.1-038"]
def restrictedSupport (format : String) : List RestrictedType :=
  if format ∈ ["0", "1", "2", "3"] then [.typeA, .typeB] else []

/-- Zadoff-Chu root sequence: `x_u(i) = e^{-jπ u i (i + 1) / L_RA}`. -/
def zcRoot (L u i : Nat) : Ph := ⟨-((u : Int) * i * (i + 1)), L⟩

/-- Cyclic shifted sequence `x_{u,v}(n) = x_u((n + C_v) mod L_RA)`. -/
@[req "REQ-38211-6.3.3.1-004" "REQ-38211-6.3.3.1-005"]
def preambleSeq (L u cv n : Nat) : Ph := zcRoot L u ((n + cv) % L)

/-- Unrestricted sets: `C_v = v · N_CS` for `v = 0 .. ⌊L_RA / N_CS⌋ - 1` when `N_CS ≠ 0`,
and `C_v = 0` when `N_CS = 0`. -/
@[req "REQ-38211-6.3.3.1-023" "REQ-38211-6.3.3.1-024"]
def cyclicShiftUnrestricted (L nCs v : Nat) : Option Nat :=
  if nCs = 0 then some 0 else if v < L / nCs then some (v * nCs) else none

/-- Number of cyclic shifts per root sequence: `⌊L_RA / N_CS⌋`, or 1 when `N_CS = 0`. -/
def shiftsPerRoot (L nCs : Nat) : Nat := if nCs = 0 then 1 else L / nCs

/-- Number of root sequences needed for 64 preambles with the unrestricted set. -/
def rootsNeeded (L nCs : Nat) : Nat := (64 + shiftsPerRoot L nCs - 1) / shiftsPerRoot L nCs

/-- Logical root index and sequence number: the order is cyclic in the table length. -/
def logicalToU (L i : Nat) : Option Nat :=
  let n := (PrachRoots.rootSeq L 0).isSome
  if n then PrachRoots.rootSeq L (i % (L - 1)) else none

/-- The 64 preambles of a PRACH occasion as pairs (logical root index, cyclic shift).
`shifts i` are the cyclic shifts `C_v` of the root of logical index `i`, `start` is the index
configured by `prach-RootSequenceIndex`. Preambles are ordered by increasing cyclic shift
within a root, then by logical root index; further roots have the consecutive logical indexes,
index 0 following `L_RA - 2`, until 64 preambles are found. -/
@[req "REQ-38211-6.3.3.1-011" "REQ-38211-6.3.3.1-016"]
def preambleList (L : Nat) (shifts : Nat → List Nat) (start : Nat) : List (Nat × Nat) :=
  ((List.range (L - 1)).flatMap fun k =>
    let i := (start + k) % (L - 1)
    ((shifts i).mergeSort (· ≤ ·)).map fun cv => (i, cv)).take 64

theorem preambleList_length_le (L : Nat) (shifts : Nat → List Nat) (start : Nat) :
    (preambleList L shifts start).length ≤ 64 := by
  unfold preambleList
  exact List.length_take_le _ _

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
@[req "REQ-38211-6.3.3.1-047" "REQ-38211-6.3.3.1-051" "REQ-38211-6.3.3.1-053"]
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

/-- Parameters of the restricted sets: `n_shift`, `d_start`, `d̄̄_start`, `d̄̄̄_start`,
`n_group`, `n̄_shift`, `n̄̄_shift`, `n̄̄̄_shift` (integers, as in the specification). -/
structure Restricted where
  nShift : Int
  dStart : Int
  dStart2 : Int
  dStart3 : Int
  nGroup : Int
  n1 : Int
  n2 : Int
  n3 : Int
  deriving DecidableEq, Repr

/-- Restricted set type A in the form of `Restricted`. -/
def restrictedAFull (L nCs d : Nat) : Option Restricted :=
  (restrictedA L nCs d).map fun (a, b, c, e) => ⟨a, b, 0, 0, c, e, 0, 0⟩

/-- Restricted set type B, six ranges of `d_u` (clause 6.3.3.1). Returns `none` when there
are no cyclic shifts in the restricted set. -/
@[req "REQ-38211-6.3.3.1-064" "REQ-38211-6.3.3.1-069"]
def restrictedB (L nCs d : Int) : Option Restricted :=
  if nCs ≤ 0 then none
  else if nCs ≤ d ∧ 5 * d < L then
    let ns := d / nCs
    let ds := 4 * d + ns * nCs
    let ng := L / ds
    some ⟨ns, ds, 0, 0, ng, max ((L - 4 * d - ng * ds) / nCs) 0, 0, 0⟩
  else if L ≤ 5 * d ∧ 4 * d + nCs ≤ L then
    let ns := (L - 4 * d) / nCs
    let ds := L - 4 * d + ns * nCs
    let ng := d / ds
    some ⟨ns, ds, 0, 0, ng, min (max ((d - ng * ds) / nCs) 0) ns, 0, 0⟩
  else if L + nCs ≤ 4 * d ∧ 7 * d < 2 * L then
    let ns := (4 * d - L) / nCs
    let ds := 4 * d - L + ns * nCs
    let ng := d / ds
    let n1 := max ((L - 3 * d - ng * ds) / nCs) 0
    let n2 := (min (d - ng * ds) (4 * d - L - n1 * nCs)) / nCs
    let n3 := (((1 - min 1 n1) * (d - ng * ds) + min 1 n1 * (4 * d - L - n1 * nCs)) / nCs) - n2
    some ⟨ns, ds, L - 3 * d + ng * ds + n1 * nCs, L - 2 * d + ng * ds + n2 * nCs, ng, n1, n2, n3⟩
  else if 2 * L ≤ 7 * d ∧ 3 * d + nCs ≤ L then
    let ns := (L - 3 * d) / nCs
    let ds := L - 3 * d + ns * nCs
    let ng := d / ds
    let n1 := max ((4 * d - L - ng * ds) / nCs) 0
    let n2 := (min (d - ng * ds) (L - 3 * d - n1 * nCs)) / nCs
    some ⟨ns, ds, d + ng * ds + n1 * nCs, 0, ng, n1, n2, 0⟩
  else if L + nCs ≤ 3 * d ∧ 5 * d < 2 * L then
    let ns := (3 * d - L) / nCs
    let ds := 3 * d - L + ns * nCs
    let ng := d / ds
    some ⟨ns, ds, 0, 0, ng, max ((L - 2 * d - ng * ds) / nCs) 0, 0, 0⟩
  else if 2 * L ≤ 5 * d ∧ 2 * d + nCs ≤ L then
    let ns := (L - 2 * d) / nCs
    let ds := 2 * (L - 2 * d) + ns * nCs
    let ng := (L - d) / ds
    some ⟨ns, ds, 0, 0, ng, max ((3 * d - L - ng * ds) / nCs) 0, 0, 0⟩
  else none

/-- Number `w` of cyclic shifts of the first group: `w = n_shift n_group + n̄_shift`. -/
@[req "REQ-38211-6.3.3.1-029"]
def restrictedW (r : Restricted) : Int := r.nShift * r.nGroup + r.n1

/-- Cyclic shift `C_v` of restricted sets type A and B (`v < w`: groups; then the
`d̄̄` and `d̄̄̄` blocks of type B). -/
@[req "REQ-38211-6.3.3.1-025"]
def cyclicShiftRestricted (r : Restricted) (nCs : Int) (v : Int) : Option Int :=
  let w := restrictedW r
  if v < 0 then none
  else if v < w then
    if r.nShift = 0 then none else some (r.dStart * (v / r.nShift) + (v % r.nShift) * nCs)
  else if v < w + r.n2 then some (r.dStart2 + (v - w) * nCs)
  else if v < w + r.n2 + r.n3 then some (r.dStart3 + (v - w - r.n2) * nCs)
  else none

/-- The shifts of a restricted set stay below `L_RA` and are pairwise different, for the
parameter ranges of every PRACH long format configuration of Table 6.3.3.1-5 (type A). -/
def shiftsDistinct (r : Restricted) (nCs : Int) : Bool :=
  let vs := ((List.range (restrictedW r + r.n2 + r.n3).toNat).map (fun k : Nat => (k : Int))).filterMap
    fun v => cyclicShiftRestricted r nCs v
  vs.eraseDups.length == vs.length

/-! ## Tests -/

#guard dU 839 1 == 1
#guard dU 839 2 == 419
#guard (dU 839 129) * 129 % 839 == 1 || (839 - dU 839 129) * 129 % 839 == 1
#guard (restrictedA 839 15 20).isSome
#guard rootsNeeded 839 0 == 64
#guard rootsNeeded 839 13 == 1
#guard longFormat 3 == some (839, 5000, 24576, 3168)
#guard cyclicShiftUnrestricted 839 13 5 == some 65
#guard cyclicShiftUnrestricted 839 13 64 == none
#guard cyclicShiftUnrestricted 839 0 3 == some 0
#guard preambleList 139 (fun _ => [0]) 136 == (List.range 64).map (fun k => ((136 + k) % 138, 0))
#guard preambleList 839 (fun _ => (List.range 40).map (· * 20)) 837 ==
  (List.range 40).map (fun k => (837, 20 * k)) ++ (List.range 24).map (fun k => (0, 20 * k))
#guard restrictedSupport "0" == [.typeA, .typeB] && restrictedSupport "A1" == []
#guard nCsLong false 15 == some 419
#guard preambleSeq 839 129 0 0 == zcRoot 839 129 0
#guard (restrictedB 839 15 (20 : Int)).isSome
#guard (restrictedAFull 839 15 20).map (shiftsDistinct · 15) == some true
#guard (restrictedB 839 15 (20 : Int)).map (shiftsDistinct · 15) == some true
#guard (((List.range 410).map (fun k : Nat => (k : Int))).filterMap fun d => (restrictedB 839 15 d).map (shiftsDistinct · 15)).all id
#guard ((List.range 410).filterMap fun d => (restrictedAFull 839 15 d).map (shiftsDistinct · 15)).all id

end FiveGLean.TS38211.Prach
