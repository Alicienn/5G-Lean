/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38214.DefaultTables

/-!
# TS 38.214 clauses 5.1.2 and 6.1.2: resource allocation

* Time domain: start and length indicator `SLIV`, valid `(S, L)` combinations
  (table 5.1.2.1-1 and its UL counterpart), default tables lookup, `j` and `Δ`.
* Frequency domain: type 1 `RIV`, type 0 resource block groups.

The `SLIV` of the spec is `N·(L−1) + S` if `L − 1 ≤ ⌊N/2⌋` and
`N·(N−L+1) + (N−1−S)` otherwise, with `N = 14` (normal CP) or `12`
(extended CP). The type 1 `RIV` has the same shape with `N = N_BWP^size`
(the spec equations were lost in the text conversion; the shape is the one of
clauses 5.1.2.1 and 5.1.2.2.2, see ambiguities.md).
-/

namespace FiveGLean.TS38214

/-- Generic start-and-length encoding (SLIV and RIV share it): `start < n`,
`1 ≤ len ≤ n − start`. -/
def slEncode (n start len : Nat) : Nat :=
  if len - 1 ≤ n / 2 then n * (len - 1) + start
  else n * (n - len + 1) + (n - 1 - start)

/-- Inverse of `slEncode`: returns `(start, len)`. -/
def slDecode (n v : Nat) : Nat × Nat :=
  let q := v / n
  let r := v % n
  if r + q + 1 ≤ n then (r, q + 1) else (n - 1 - r, n + 1 - q)

/-- Number of symbols per slot: 14 for normal CP, 12 for extended CP. -/
def symbolsPerSlot (extendedCp : Bool) : Nat := if extendedCp then 12 else 14

/-- Clauses 5.1.2.1 and 6.1.2.1: `SLIV` of a symbol allocation. -/
@[req "REQ-38214-5.1.2.1-010" "REQ-38214-5.1.2.1-011" "REQ-38214-5.1.2.1-012"
  "REQ-38214-5.1.2.1-013"]
def sliv (extendedCp : Bool) (s l : Nat) : Nat := slEncode (symbolsPerSlot extendedCp) s l

/-- Decodes `SLIV` into `(S, L)`. -/
def slivDecode (extendedCp : Bool) (v : Nat) : Nat × Nat :=
  slDecode (symbolsPerSlot extendedCp) v

/-- Valid `(S, L)` of a start and length encoding: `n ≥ 1`, `1 ≤ L ≤ n − S`. -/
def slValid (n s l : Nat) : Bool := decide (s < n ∧ 1 ≤ l ∧ l ≤ n - s)

/-- Round trip of the start and length encoding for `n = 14` (all valid pairs). -/
theorem slDecode_slEncode_14 : ∀ s < 14, ∀ l < 15, 1 ≤ l → l ≤ 14 - s →
    slDecode 14 (slEncode 14 s l) = (s, l) := by decide

/-- Round trip of the start and length encoding for `n = 12` (all valid pairs). -/
theorem slDecode_slEncode_12 : ∀ s < 12, ∀ l < 13, 1 ≤ l → l ≤ 12 - s →
    slDecode 12 (slEncode 12 s l) = (s, l) := by decide

/-- `SLIV` round trip for both cyclic prefix lengths. -/
@[req "REQ-38214-5.1.2.1-010"]
theorem slivDecode_sliv (ext : Bool) (s l : Nat)
    (hs : s < symbolsPerSlot ext) (hl : 1 ≤ l) (hle : l ≤ symbolsPerSlot ext - s) :
    slivDecode ext (sliv ext s l) = (s, l) := by
  cases ext
  · exact slDecode_slEncode_14 s hs l (by simp [symbolsPerSlot] at *; omega) hl hle
  · exact slDecode_slEncode_12 s hs l (by simp [symbolsPerSlot] at *; omega) hl hle

/-- Table 5.1.2.1-1: valid PDSCH `(S, L)` combinations. `typeAPos3` tells whether
`dmrs-TypeA-Position = 3` (needed for `S = 3` of type A). For type B with
extended CP, `L ∈ {2, 4, 6}`. -/
@[req "REQ-38214-5.1.2.1-015" "REQ-38214-5.1.2.1-026" "REQ-38214-5.1.2.1-027"
  "REQ-38214-5.1.2.1-028" "REQ-38214-5.1.2.1-029"]
def pdschSlValid (extendedCp : Bool) (mapping : MappingType) (typeAPos3 : Bool)
    (s l : Nat) : Bool :=
  match extendedCp, mapping with
  | false, .typeA => (s ≤ 2 || (s == 3 && typeAPos3)) && decide (3 ≤ l ∧ l ≤ 14) &&
      decide (3 ≤ s + l ∧ s + l ≤ 14)
  | false, .typeB => decide (s ≤ 12 ∧ 2 ≤ l ∧ l ≤ 13 ∧ 2 ≤ s + l ∧ s + l ≤ 14)
  | true, .typeA => (s ≤ 2 || (s == 3 && typeAPos3)) && decide (3 ≤ l ∧ l ≤ 12) &&
      decide (3 ≤ s + l ∧ s + l ≤ 12)
  | true, .typeB => decide (s ≤ 10 ∧ (l = 2 ∨ l = 4 ∨ l = 6) ∧ 2 ≤ s + l ∧ s + l ≤ 12)

/-- A resolved PDSCH allocation row. -/
structure PdschAlloc where
  k0 : Nat
  s : Nat
  l : Nat
  mapping : MappingType
  deriving DecidableEq, Repr

/-- Default PDSCH allocation A (normal or extended CP): the row `m + 1` for
`dmrs-TypeA-Position = pos` (2 or 3), where `m` is the value of the
`Time domain resource assignment` field. -/
@[req "REQ-38214-5.1.2.1-001" "REQ-38214-5.1.2.1-003"]
def pdschDefaultLookup (tbl : List TdRow) (pos m : Nat) : Option PdschAlloc :=
  (tbl.find? fun r => r.row == m + 1 && r.dmrsPos.contains pos).map
    fun r => ⟨r.k0, r.s, r.l, r.mapping⟩

/-- Table 5.1.2.1.1-2 / -3 lookup for default A. -/
def pdschDefaultA? (extendedCp : Bool) (pos m : Nat) : Option PdschAlloc :=
  pdschDefaultLookup (if extendedCp then pdschDefaultAExt else pdschDefaultA) pos m

/-- Table 6.1.2.1.1-4: the value `j` for `μ_PUSCH`. -/
def puschJ : Nat → Option Nat
  | 0 => some 1 | 1 => some 1 | 2 => some 2 | 3 => some 3
  | 5 => some 11 | 6 => some 21 | _ => none

/-- Table 6.1.2.1.1-5: the extra slot delay `Δ` for Msg3 for `μ_PUSCH`. -/
def puschDelta : Nat → Option Nat
  | 0 => some 2 | 1 => some 3 | 2 => some 4 | 3 => some 6
  | 5 => some 24 | 6 => some 48 | _ => none

/-- A resolved PUSCH allocation row. -/
structure PuschAlloc where
  k2 : Nat
  s : Nat
  l : Nat
  mapping : MappingType
  deriving DecidableEq, Repr

/-- Default PUSCH allocation A: row `m + 1`, with `K₂ = j + offset` for the
subcarrier spacing configuration `muPusch`. -/
@[req "REQ-38214-6.1.2.1-001"]
def puschDefaultA? (extendedCp : Bool) (muPusch m : Nat) : Option PuschAlloc := do
  let j ← puschJ muPusch
  let r ← (if extendedCp then puschDefaultAExt else puschDefaultA).find? (·.row == m + 1)
  pure ⟨j + r.k2Off, r.s, r.l, r.mapping⟩

/-! ### Frequency domain, type 1 -/

/-- Type 1 `RIV` for starting RB `rbStart` and length `lRBs` in a BWP of `n` PRBs
(clauses 5.1.2.2.2 and 6.1.2.2.2). -/
@[req "REQ-38214-5.1.2.2.2-003" "REQ-38214-5.1.2.2.2-004" "REQ-38214-5.1.2.2.2-005"
  "REQ-38214-5.1.2.2.2-006" "REQ-38214-5.1.2.2.2-007"]
def riv (n rbStart lRBs : Nat) : Nat := slEncode n rbStart lRBs

/-- Decodes a type 1 `RIV` into `(RB_start, L_RBs)`. -/
def rivDecode (n v : Nat) : Nat × Nat := slDecode n v

/-- Round trip of the type 1 `RIV` over a fixed bandwidth part size, for all
valid allocations. -/
theorem slDecode_slEncode (n s l : Nat) (hs : s < n) (hl : 1 ≤ l) (hle : l ≤ n - s) :
    slDecode n (slEncode n s l) = (s, l) := by
  unfold slEncode slDecode
  by_cases h : l - 1 ≤ n / 2
  · simp only [h, if_true]
    have hq : (n * (l - 1) + s) / n = l - 1 := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hs] <;> simp
    have hr : (n * (l - 1) + s) % n = s := by
      rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hs
    rw [hq, hr]
    have : s + (l - 1) + 1 ≤ n := by omega
    simp [this] <;> omega
  · simp only [h, if_false]
    have hl' : n - l + 1 ≤ n := by omega
    have hs' : n - 1 - s < n := by omega
    have hq : (n * (n - l + 1) + (n - 1 - s)) / n = n - l + 1 := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hs'] <;> simp
    have hr : (n * (n - l + 1) + (n - 1 - s)) % n = n - 1 - s := by
      rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hs'
    rw [hq, hr]
    have : ¬ (n - 1 - s + (n - l + 1) + 1 ≤ n) := by omega
    simp [this] <;> omega

/-- Type 1 `RIV` round trip. -/
@[req "REQ-38214-5.1.2.2.2-003" "REQ-38214-5.1.2.2.2-007"]
theorem rivDecode_riv (n s l : Nat) (hs : s < n) (hl : 1 ≤ l) (hle : l ≤ n - s) :
    rivDecode n (riv n s l) = (s, l) := slDecode_slEncode n s l hs hl hle

/-- DCI format 1_0 in a USS derived from a CSS size (clause 5.1.2.2.2): the
scaling factor `K` is the largest value in `{1, 2, 4, 8}` with `K ≤ N_BWP / N_init`
if `N_BWP > N_init`, and `1` otherwise. -/
@[req "REQ-38214-5.1.2.2.2-015"]
def rivK (nBwp nInit : Nat) : Nat :=
  if nBwp > nInit then
    if 8 * nInit ≤ nBwp then 8 else if 4 * nInit ≤ nBwp then 4
    else if 2 * nInit ≤ nBwp then 2 else 1
  else 1

/-- `RIV` of the fallback DCI 1_0 in a USS with a CSS-derived size: the allocation
is expressed in units of `K` PRBs over the initial size. -/
@[req "REQ-38214-5.1.2.2.2-008" "REQ-38214-5.1.2.2.2-011" "REQ-38214-5.1.2.2.2-012"
  "REQ-38214-5.1.2.2.2-013" "REQ-38214-5.1.2.2.2-014"]
def rivFallback (nBwp nInit rbStart lRBs : Nat) : Nat :=
  slEncode nInit (rbStart / rivK nBwp nInit) (lRBs / rivK nBwp nInit)

/-! ### Frequency domain, type 0 -/

/-- Table 5.1.2.2.1-1 (and 6.1.2.2.1-1): nominal RBG size `P` for the BWP size
and configuration 1 or 2 (configuration 3 is `cfg = 3`). -/
@[req "REQ-38214-5.1.2.2.1-004" "REQ-38214-5.1.2.2.1-005" "REQ-38214-5.1.2.2.1-006"
  "REQ-38214-5.1.2.2.1-007"]
def nominalRbgSize (bwpSize cfg : Nat) : Option Nat :=
  if bwpSize = 0 ∨ bwpSize > 275 then none
  else
    let row := if bwpSize ≤ 36 then 0 else if bwpSize ≤ 72 then 1
      else if bwpSize ≤ 144 then 2 else 3
    match cfg with
    | 1 => some [2, 4, 8, 16][row]!
    | 2 => some [4, 8, 16, 16][row]!
    | 3 => some [8, 16, 32, 32][row]!
    | _ => none

/-- Number of RBGs `N_RBG = ⌈(N_size + (N_start mod P)) / P⌉`. -/
@[req "REQ-38214-5.1.2.2.1-008"]
def numRbg (nStart nSize p : Nat) : Nat := cdiv' (nSize + nStart % p) p
where cdiv' (a b : Nat) : Nat := (a + b - 1) / b

/-- Size of RBG `i`: the first is `P − N_start mod P`, the last is
`(N_start + N_size) mod P` if that is non-zero and `P` otherwise, the others
are `P`. If there is a single RBG it spans the whole BWP (see ambiguities.md). -/
@[req "REQ-38214-5.1.2.2.1-009" "REQ-38214-5.1.2.2.1-010" "REQ-38214-5.1.2.2.1-011"]
def rbgSize (nStart nSize p i : Nat) : Nat :=
  let n := numRbg nStart nSize p
  if n = 1 then nSize
  else if i = 0 then p - nStart % p
  else if i + 1 = n then (if (nStart + nSize) % p = 0 then p else (nStart + nSize) % p)
  else p

/-- The sizes of all RBGs, in order of increasing frequency. -/
def rbgSizes (nStart nSize p : Nat) : List Nat :=
  (List.range (numRbg nStart nSize p)).map (rbgSize nStart nSize p)

/-- Type 0 allocation: the bitmap (MSB first, one bit per RBG, `true` = allocated)
gives the set of allocated PRBs of the BWP as `(first PRB, count)` runs. -/
@[req "REQ-38214-5.1.2.2.1-014" "REQ-38214-5.1.2.2.1-015" "REQ-38214-5.1.2.2.1-016"
  "REQ-38214-5.1.2.2.1-017"]
def type0Prbs (nStart nSize p : Nat) (bitmap : List Bool) : List Nat :=
  let sizes := rbgSizes nStart nSize p
  let rec go : List Nat → List Bool → Nat → List Nat
    | s :: ss, b :: bs, off =>
        (if b then (List.range s).map (off + ·) else []) ++ go ss bs (off + s)
    | _, _, _ => []
  go sizes bitmap 0

end FiveGLean.TS38214
