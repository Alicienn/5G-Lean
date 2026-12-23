/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36211.Frame

/-!
# TS 36.211 clauses 5.4 and 5.4A: physical uplink control channels

Resource mapping of PUCCH formats 1 and 2 (orthogonal cover index, cyclic shift, slot hopping),
the orthogonal sequences, block-wise spreading and the physical resource blocks. The main result
is that different format 1 resource indices of one resource block never share the pair
(orthogonal sequence, cyclic shift), which is what lets the UEs be separated. Formulas and tables
were read from the rendered document.
-/

namespace FiveGLean.TS36211.Pucch

/-- Subcarriers per resource block. -/
def nSc : Nat := 12

/-! ## Format 1, 1a, 1b (clause 5.4.1) -/

/-- Number of orthogonal cover indices per cyclic shift: 3 (normal CP), 2 (extended). -/
def coverCount (ext : Bool) : Nat := if ext then 2 else 3

/-- `n_cs^(1)`, `Δ_shift^PUCCH`, cyclic prefix. -/
structure Config where
  nCs1 : Nat
  delta : Nat
  ext : Bool
  deriving DecidableEq, Repr

/-- Whether index `n` falls in the mixed resource block: `n < c · N_cs^(1) / Δ`. -/
def inMixed (g : Config) (n : Nat) : Bool := n < coverCount g.ext * g.nCs1 / g.delta

/-- `N'`: `N_cs^(1)` in the mixed block, else 12. -/
def nPrime (g : Config) (n : Nat) : Nat := if inMixed g n then g.nCs1 else nSc

/-- Resource index inside the block in the first slot (`n_s mod 2 = 0`). -/
def firstSlotIndex (g : Config) (n : Nat) : Nat :=
  if inMixed g n then n
  else (n - coverCount g.ext * g.nCs1 / g.delta) % (coverCount g.ext * nSc / g.delta)

/-- Resource index in the second slot, from that of the first. -/
def secondSlotIndex (g : Config) (n n' : Nat) : Nat :=
  let c := coverCount g.ext
  if inMixed g n then
    let h := (n' + if g.ext then 0 else 2) % (c * g.nCs1 / g.delta)
    h / c + h % c * g.nCs1 / g.delta
  else (c * (n' + 1)) % (c * nSc / g.delta + 1) - 1

/-- `(n_oc, shift offset)` of an index `n'` in a block with `N'` cyclic shifts. -/
def coverAndShift (ext : Bool) (delta np n' : Nat) : Nat × Nat :=
  let noc := if ext then 2 * (n' * delta / np) else n' * delta / np
  let off := if ext then noc / 2 else noc % delta
  (noc, (n' * delta + off) % np)

/-- `n_cs(n_s, l)`: the cell-specific shift plus the offset of the resource, modulo 12. -/
def cyclicShift (cell off : Nat) : Nat := (cell + off) % nSc

/-- The possible values of `N'`: the whole block, or a multiple of `Δ` below 8. -/
def blockShifts (delta : Nat) : List Nat :=
  12 :: ((List.range 8).filter fun n => 0 < n && n % delta == 0)

/-- In a resource block with `N'` cyclic shifts, the `c · N' / Δ` resource indices get pairwise
different (cover, shift) pairs, for both cyclic prefixes and every `Δ_shift`. -/
theorem coverAndShift_distinct :
    ∀ delta ∈ [1, 2, 3], ∀ np ∈ blockShifts delta, ∀ ext ∈ [false, true],
      ((List.range (coverCount ext * np / delta)).map (coverAndShift ext delta np)).Nodup := by
  decide +kernel

/-- The cell-specific hopping keeps different offsets different. -/
theorem cyclicShift_inj {cell a b : Nat} (ha : a < 12) (hb : b < 12)
    (e : cyclicShift cell a = cyclicShift cell b) : a = b := by
  unfold cyclicShift nSc at e; omega

/-- The second-slot remapping of the non-mixed block is a permutation of its indices. -/
theorem secondSlot_permutation :
    ∀ delta ∈ [1, 2, 3], ∀ ext ∈ [false, true],
      let size := coverCount ext * 12 / delta
      let f := fun n' => secondSlotIndex ⟨0, delta, ext⟩ size n'
      ((List.range size).map f).Nodup ∧ ∀ n' < size, f n' < size := by
  decide +kernel

/-- `[cell shift, n_oc, n_cs]` of PUCCH format 1 resource `n` in the first slot. -/
@[req "REQ-36211-5.4.1-003"]
def format1Resource (g : Config) (cell n : Nat) : Nat × Nat :=
  let r := coverAndShift g.ext g.delta (nPrime g n) (firstSlotIndex g n)
  (r.1, cyclicShift cell r.2)

/-! ## Format 2, 2a, 2b (clause 5.4.2) -/

/-- Index in the first slot: `n mod 12`, or shifted past the mixed block. -/
def format2FirstSlot (nRb2 nCs1 n : Nat) : Nat :=
  if n < nSc * nRb2 then n % nSc else (n + nCs1 + 1) % nSc

/-- Index in the second slot. -/
def format2SecondSlot (nRb2 n n' : Nat) : Nat :=
  if n < nSc * nRb2 then (nSc * (n' + 1)) % (nSc + 1) - 1
  else ((10 - (n : Int)) % 12).toNat

/-- `n_cs` of PUCCH format 2: cell shift plus index, modulo 12; the symbols `d(0..9)` are each
multiplied by the sequence with this shift. -/
@[req "REQ-36211-5.4.2-004"]
def format2CyclicShift (cell n' : Nat) : Nat := cyclicShift cell n'

/-- In the second slot the index of a non-mixed resource is mirrored, `11 - n'`. -/
theorem format2SecondSlot_mirror :
    ∀ n' < 12, format2SecondSlot 1 0 n' = 11 - n' := by decide

/-! ## Orthogonal sequences (Tables 5.4.1-2, 5.4.1-3, 5.4.2A-1, 5.4.2C-2) -/

/-- Table 5.4.1-2 (`N_SF = 4`), entries ±1. -/
def w4 : List (List Int) := [[1, 1, 1, 1], [1, -1, 1, -1], [1, -1, -1, 1]]

/-- Table 5.4.2A-1 with `N_SF = 4`. -/
def w4f3 : List (List Int) := [[1, 1, 1, 1], [1, -1, 1, -1], [1, 1, -1, -1], [1, -1, -1, 1]]

/-- Table 5.4.2C-2 (format 5). -/
def w12 : List (List Int) :=
  [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1]]

/-- Table 5.4.1-3 (`N_SF = 3`): exponents of `e^{j2π/3}`. -/
def w3 : List (List Nat) := [[0, 0, 0], [0, 1, 2], [0, 2, 1]]

/-- Table 5.4.2A-1 with `N_SF = 5`: exponents of `e^{j2π/5}`. -/
def w5 : List (List Nat) :=
  [[0, 0, 0, 0, 0], [0, 1, 2, 3, 4], [0, 2, 4, 1, 3], [0, 3, 1, 4, 2], [0, 4, 3, 2, 1]]

/-- Integer dot product. -/
def dot (a b : List Int) : Int := (List.zipWith (· * ·) a b).foldl (· + ·) 0

/-- Different real sequences of each table are orthogonal. -/
theorem real_tables_orthogonal :
    (∀ a ∈ w4, ∀ b ∈ w4, a ≠ b → dot a b = 0) ∧
    (∀ a ∈ w4f3, ∀ b ∈ w4f3, a ≠ b → dot a b = 0) ∧
    (∀ a ∈ w12, ∀ b ∈ w12, a ≠ b → dot a b = 0) := by decide

/-- Exponents of `a · conj b` for two sequences of `p`-th roots of unity. -/
def quotExps (p : Nat) (a b : List Nat) : List Nat := List.zipWith (fun x y => (x + p - y) % p) a b

/-- For the root-of-unity tables, two different sequences have a quotient that runs through all
`p`-th roots once, so their inner product is the sum of all roots, which is zero. -/
theorem root_tables_orthogonal :
    (∀ a ∈ w3, ∀ b ∈ w3, a ≠ b → (quotExps 3 a b).Nodup ∧ (quotExps 3 a b).length = 3) ∧
    (∀ a ∈ w5, ∀ b ∈ w5, a ≠ b → (quotExps 5 a b).Nodup ∧ (quotExps 5 a b).length = 5) := by
  decide

/-! ## Block-wise spreading -/

/-- `z(m N + n) = w(m) · y(n)`. -/
def spread {α : Type} [Mul α] (w y : List α) : List α := w.flatMap fun a => y.map (a * ·)

theorem spread_length {α : Type} [Mul α] (w y : List α) :
    (spread w y).length = w.length * y.length := by
  induction w with
  | nil => simp [spread]
  | cons a w ih =>
    simp only [spread, List.flatMap_cons, List.length_append, List.length_map] at ih ⊢
    rw [ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- PUCCH format 1: the 12-element symbol `y` is multiplied by the sequence `S(n_s) w(m)`, for
`m < N_SF`, and repeated for `m' = 0, 1`. -/
@[req "REQ-36211-5.4.1-004" "REQ-36211-5.4A.2.2-001"]
def format1Spread {α : Type} [Mul α] (s : α) (w y : List α) : List α := spread (w.map (s * ·)) y

/-- PUCCH format 3: block `n` takes the first or the second 12 symbols according to the half it
belongs to, multiplied by the sequence value and the cell-specific phase. -/
@[req "REQ-36211-5.4.2A-004"]
def format3Block {α : Type} [Mul α] [Inhabited α] (d : List α) (coef : α) (second : Bool)
    (i : Nat) : α :=
  coef * d[if second then nSc + i else i]!

/-- The blocks are cyclically shifted: `ỹ_n(i) = y_n((i + n_cs^cell(n_s, l)) mod 12)`. -/
@[req "REQ-36211-5.4.2A-005"]
def shiftBlock {α : Type} (nCsCell : Nat) (y : Nat → α) (i : Nat) : α := y ((i + nCsCell) % nSc)

/-- Shifting by `k` and then by `12 - k mod 12` returns the block. -/
theorem shiftBlock_inverse {α : Type} (k : Nat) (y : Nat → α) (i : Nat) (h : i < 12) :
    shiftBlock (12 - k % 12) (shiftBlock k y) i = y i := by
  unfold shiftBlock nSc
  congr 1
  omega

/-- PUCCH format 5: `y_n(i) = w(i) · d(i mod 6 + 6 n)`, with `N_SF = 2`. -/
@[req "REQ-36211-5.4.2C-004" "REQ-36211-5.4.2C-005"]
def format5Block {α : Type} [Mul α] [Inhabited α] (w d : List α) (n i : Nat) : α :=
  w[i]! * d[i % (nSc / 2) + n * (nSc / 2)]!

/-- Number of SC-FDMA symbols `(N_0, N_1)` of formats 4 and 5 (Table 5.4.2C-1). -/
def symbolsPerSlot (shortened ext : Bool) : Nat × Nat :=
  match shortened, ext with
  | false, false => (6, 6)
  | false, true => (5, 5)
  | true, false => (6, 5)
  | true, true => (5, 4)

/-! ## Transform precoding bandwidths -/

/-- `m = 2^a · 3^b · 5^c`: strip the factors 2, 3 and 5. -/
def is235 (m : Nat) : Bool :=
  let rec strip (p n : Nat) : Nat → Nat
    | 0 => n
    | fuel + 1 => if 1 < p ∧ 0 < n ∧ n % p = 0 then strip p (n / p) fuel else n
  strip 5 (strip 3 (strip 2 m m) m) m == 1

/-- Bandwidth of PUCCH format 4 and SPUCCH format 4: `M_RB = 2^a 3^b 5^c ≤ N_RB^UL`. -/
@[req "REQ-36211-5.4.2B-005" "REQ-36211-5.4A.4.1-004"]
def format4BandwidthOk (mRb nUlRb : Nat) : Bool := is235 mRb && mRb ≤ nUlRb

theorem is235_small :
    (List.range 31).filter is235 = [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 25, 27, 30] := by
  decide +kernel

/-! ## Physical resource blocks (clause 5.4.3) -/

/-- `m` of formats 1, 1a, 1b. -/
def m1 (g : Config) (nRb2 n : Nat) : Nat :=
  if inMixed g n then nRb2
  else (n - coverCount g.ext * g.nCs1 / g.delta) / (coverCount g.ext * nSc / g.delta)
    + nRb2 + (g.nCs1 + 7) / 8

/-- `m` of formats 2, 3 and 5: `⌊n/12⌋`, `⌊n/N_SF,0⌋` and `n`. -/
def m2 (n : Nat) : Nat := n / nSc

/-- Resource block of PUCCH formats 1 to 3 and 5 in slot `n_s` (non-BL/CE). -/
def nPrb (nUlRb m ns : Nat) : Nat :=
  if (m + ns % 2) % 2 = 0 then m / 2 else nUlRb - 1 - m / 2

/-- Resource block of PUCCH format 4: `m` in even slots, mirrored in odd ones. -/
def nPrb4 (nUlRb m ns : Nat) : Nat := if ns % 2 = 0 then m else nUlRb - 1 - m

/-- Two different values of `m` below `N_RB^UL` never use the same resource block in a slot. -/
theorem nPrb_injective {N m m' ns : Nat} (h : m < N) (h' : m' < N) (e : nPrb N m ns = nPrb N m' ns) :
    m = m' := by
  unfold nPrb at e
  split at e <;> split at e <;> omega

/-- The two slots of a subframe mirror the resource block (frequency hopping). -/
theorem nPrb_hops {N m : Nat} (h : m < N) : nPrb N m 1 = N - 1 - nPrb N m 0 := by
  unfold nPrb
  split <;> split <;> omega

/-- Coverage-enhanced PUCCH: `m'(j)` swaps `m` with its neighbour in odd hopping intervals. -/
def mPrime (m j : Nat) : Nat := if j % 2 = 0 then m else if m % 2 = 0 then m + 1 else m - 1

/-- Resource block of BL/CE PUCCH in subframe `i`, with hopping interval `nCh`. -/
def nPrbCe (nUlRb m i nCh : Nat) : Nat :=
  let m' := mPrime m (i / nCh)
  if m' % 2 = 0 then m' / 2 else nUlRb - 1 - m' / 2

/-- PUCCH is mapped in order of subcarrier, then symbol, then slot, on the elements that carry
no reference signal. -/
@[req "REQ-36211-5.4.3-002" "REQ-36211-5.4A.5-002"]
def mappingOrder (rs : Nat × Nat × Nat → Bool) (nSym : Nat) (slots : List Nat) :
    List (Nat × Nat × Nat) :=
  (slots.flatMap fun s => (List.range nSym).flatMap fun l =>
    (List.range nSc).map fun k => (k, l, s)).filter fun e => !rs e

/-- The scaled block of symbols is mapped in sequence, from its first symbol, on the elements of
the assigned resource blocks in the mapping order. -/
@[req "REQ-36211-5.4.3-001" "REQ-36211-5.4A.5-001"]
def mapping {α : Type} (rs : Nat × Nat × Nat → Bool) (nSym : Nat) (slots : List Nat)
    (z : List α) : List ((Nat × Nat × Nat) × α) :=
  (mappingOrder rs nSym slots).zip z

theorem mapping_no_rs {α : Type} (rs : Nat × Nat × Nat → Bool) (nSym : Nat) (slots : List Nat)
    (z : List α) : ∀ p ∈ mapping rs nSym slots z, rs p.1 = false := by
  intro p hp
  have h := (List.of_mem_zip hp).1
  simp only [mappingOrder, List.mem_filter] at h
  simpa using h.2

/-- The shortened format leaves the last symbol of the second slot empty. -/
@[req "REQ-36211-5.4.3-004" "REQ-36211-5.4A.5-004"]
def usesShortenedFormat (srsSimultaneous : Bool) (servingCells : Nat) : Bool :=
  srsSimultaneous && servingCells == 1

/-- A symbol of a partially reserved subframe or a BL/CE retuning gap still counts in the mapping
but is not transmitted. -/
@[req "REQ-36211-5.4.3-003" "REQ-36211-5.4.3-005"]
def symbolSent (reserved retuning : Bool) : Bool := !reserved && !retuning

/-- SPUCCH formats 1 resources of one resource set share the pair of resource blocks. -/
@[req "REQ-36211-5.4A.5-003"]
def spucchResourceSetOk (prbs : List Nat) : Bool :=
  prbs.length ≤ 4 && prbs.all (· == prbs.headD 0)

end FiveGLean.TS36211.Pucch
