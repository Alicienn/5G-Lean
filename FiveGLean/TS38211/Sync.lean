/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38211.Sequences

/-!
# TS 38.211 clause 7.4.2 and 7.4.3: synchronization signals and SS/PBCH block

* 7.4.2.1: the 1008 physical-layer cell identities `N_ID^cell = 3 N_ID^(1) + N_ID^(2)`.
* 7.4.2.2: PSS sequence (length 127 m-sequence).
* 7.4.2.3: SSS sequence (product of two shifted m-sequences).
* 7.4.3.1: time-frequency structure of the SS/PBCH block (Table 7.4.3.1-1),
  PBCH DM-RS positions and the resource element counts.
* 7.4.3.1.3: PBCH DM-RS sequence initialisation.

The equations were checked against the rendered specification (AMB-3850).
-/

namespace FiveGLean.TS38211.Sync

open Sequences Modulation

/-! ## Cell identity (7.4.2.1) -/

/-- `N_ID^cell = 3 N_ID^(1) + N_ID^(2)` with `N_ID^(1) ∈ 0..335`, `N_ID^(2) ∈ 0..2`. -/
def cellId (n1 n2 : Nat) : Nat := 3 * n1 + n2

/-- The cell identity group and the identity within the group. -/
def cellGroup (id : Nat) : Nat := id / 3
def cellInGroup (id : Nat) : Nat := id % 3

/-- The 1008 identities are in bijection with the pairs `(N_ID^(1), N_ID^(2))`. -/
theorem cellId_bijective (n1 n2 : Nat) (h2 : n2 < 3) :
    cellGroup (cellId n1 n2) = n1 ∧ cellInGroup (cellId n1 n2) = n2 := by
  unfold cellGroup cellInGroup cellId; omega

theorem cellId_lt (n1 n2 : Nat) (h1 : n1 < 336) (h2 : n2 < 3) : cellId n1 n2 < 1008 := by
  unfold cellId; omega

/-- There are 1008 unique physical-layer cell identities: `3 N_ID^(1) + N_ID^(2)` for
`N_ID^(1) ∈ 0..335` and `N_ID^(2) ∈ 0..2` runs through `0 .. 1007`, each once. -/
@[req "REQ-38211-7.4.2.1-001"]
theorem cellIds_all :
    (List.range 336).flatMap (fun n1 => (List.range 3).map (cellId n1)) = List.range 1008 := by
  decide +kernel

/-! ## PSS and SSS (7.4.2.2, 7.4.2.3) -/

/-- m-sequence of length 127 from `x(i + 7) = (Σ_{t ∈ taps} x(i + t)) mod 2`. -/
def mseq127 (init : List Nat) (taps : List Nat) : Array Nat :=
  lfsr init.toArray taps 120

/-- PSS m-sequence: `x(i + 7) = (x(i + 4) + x(i)) mod 2`, `[x6 .. x0] = [1 1 1 0 1 1 0]`. -/
@[req "REQ-38211-7.4.2.2.1-008"]
def xPss : Array Nat := mseq127 [0, 1, 1, 0, 1, 1, 1] [4, 0]

/-- `d_PSS(n) = 1 - 2 x((n + 43 N_ID^(2)) mod 127)`. -/
@[req "REQ-38211-7.4.2.2.1-003" "REQ-38211-7.4.2.2.1-004"]
def pss (n2 n : Nat) : Int := 1 - 2 * (xPss[(n + 43 * n2) % 127]! : Int)

/-- First SSS m-sequence `x₀(i + 7) = (x₀(i + 4) + x₀(i)) mod 2`. -/
@[req "REQ-38211-7.4.2.3.1-011"]
def xSss0 : Array Nat := mseq127 [1, 0, 0, 0, 0, 0, 0] [4, 0]

/-- Second SSS m-sequence `x₁(i + 7) = (x₁(i + 1) + x₁(i)) mod 2`. -/
@[req "REQ-38211-7.4.2.3.1-012"]
def xSss1 : Array Nat := mseq127 [1, 0, 0, 0, 0, 0, 0] [1, 0]

/-- `d_SSS(n) = [1 - 2 x₀((n + m₀) mod 127)] [1 - 2 x₁((n + m₁) mod 127)]` with
`m₀ = 15 ⌊N1/112⌋ + 5 N2` and `m₁ = N1 mod 112`. -/
@[req "REQ-38211-7.4.2.3.1-004" "REQ-38211-7.4.2.3.1-005" "REQ-38211-7.4.2.3.1-006"]
def sss (n1 n2 n : Nat) : Int :=
  let m0 := 15 * (n1 / 112) + 5 * n2
  let m1 := n1 % 112
  (1 - 2 * (xSss0[(n + m0) % 127]! : Int)) * (1 - 2 * (xSss1[(n + m1) % 127]! : Int))

/-- Both synchronization sequences have length 127. -/
def syncLength : Nat := 127

theorem mseq_len : xPss.size = 127 ∧ xSss0.size = 127 ∧ xSss1.size = 127 := by decide +kernel

/-- PSS values are `±1`. -/
theorem pss_pm1 : ∀ n2 ∈ [0, 1, 2], ∀ n ∈ List.range 127, pss n2 n = 1 ∨ pss n2 n = -1 := by decide +kernel

/-- SSS values are `±1` (checked for the boundary identity groups of each `m₀` step). -/
theorem sss_pm1 : ∀ n1 ∈ [0, 1, 111, 112, 223, 224, 335], ∀ n2 ∈ [0, 1, 2], ∀ n ∈ List.range 127,
    sss n1 n2 n = 1 ∨ sss n1 n2 n = -1 := by decide +kernel

/-- The three PSS sequences are pairwise different. -/
theorem pss_distinct : ((List.range 127).map (pss 0)) ≠ ((List.range 127).map (pss 1)) ∧
    ((List.range 127).map (pss 0)) ≠ ((List.range 127).map (pss 2)) ∧
    ((List.range 127).map (pss 1)) ≠ ((List.range 127).map (pss 2)) := by decide +kernel

/-- The PSS of `N_ID^(2)` is the base sequence shifted by `43 N_ID^(2)`. -/
theorem pss_shift (n2 n : Nat) : pss n2 n = pss 0 (n + 43 * n2) := by
  unfold pss; simp

/-! ## SS/PBCH block structure (7.4.3.1) -/

/-- Number of OFDM symbols and of subcarriers of an SS/PBCH block. -/
def ssbSymbols : Nat := 4
def ssbSubcarriers : Nat := 240

/-- Channel or signal occupying a resource element of the block (Table 7.4.3.1-1). -/
inductive ReKind | pss | sss | zero | pbch | dmrs
  deriving DecidableEq, Repr

/-- Resource element kind at symbol `l ∈ 0..3`, subcarrier `k ∈ 0..239`, for the PBCH
DM-RS shift `ν = N_ID^cell mod 4`. -/
@[req "REQ-38211-7.4.3.1-031" "REQ-38211-7.4.3.1-032" "REQ-38211-7.4.3.1-033" "REQ-38211-7.4.3.1-034"]
def reKind (ν l k : Nat) : Option ReKind :=
  if 240 ≤ k ∨ 4 ≤ l then none
  else if l = 0 then some (if 56 ≤ k ∧ k ≤ 182 then .pss else .zero)
  else if l = 2 then
    some (if 56 ≤ k ∧ k ≤ 182 then .sss
          else if 48 ≤ k ∧ k ≤ 191 then .zero
          else if k % 4 = ν then .dmrs else .pbch)
  else some (if k % 4 = ν then .dmrs else .pbch)

/-- The SS/PBCH block for the DM-RS shift `ν`: 4 OFDM symbols numbered 0 to 3, each of 240
contiguous subcarriers numbered 0 to 239, with the channel or signal of every element. -/
@[req "REQ-38211-7.4.3.1-001" "REQ-38211-7.4.3.1-002"]
def ssbBlock (ν : Nat) : List (List (Option ReKind)) :=
  (List.range ssbSymbols).map fun l => (List.range ssbSubcarriers).map (reKind ν l)

theorem ssbBlock_shape (ν : Nat) :
    (ssbBlock ν).length = 4 ∧ ∀ row ∈ ssbBlock ν, row.length = 240 := by
  refine ⟨by simp [ssbBlock, ssbSymbols], fun row h => ?_⟩
  simp only [ssbBlock, List.mem_map] at h
  obtain ⟨l, _, rfl⟩ := h
  simp [ssbSubcarriers]

/-- Whether the PBCH symbols are mapped to the resource element `(k, l)` of the block: the
element belongs to the PBCH in Table 7.4.3.1-1 and is not used for its demodulation
reference signals. -/
@[req "REQ-38211-7.4.3.1.3-002"]
def pbchRe (ν l k : Nat) : Bool := reKind ν l k == some .pbch

/-- Number of resource elements of a given kind in the block. -/
def countKind (ν : Nat) (kd : ReKind) : Nat :=
  ((List.range 4).map fun l =>
    ((List.range 240).filter fun k => reKind ν l k == some kd).length).sum

/-- PSS and SSS each occupy 127 subcarriers. -/
theorem sync_re_counts : ∀ ν ∈ [0, 1, 2, 3], countKind ν .pss = 127 ∧ countKind ν .sss = 127 := by
  decide +kernel

/-- PBCH DM-RS: 144 resource elements; PBCH data: 432 resource elements (864 QPSK bits). -/
theorem pbch_re_counts : ∀ ν ∈ [0, 1, 2, 3], countKind ν .dmrs = 144 ∧ countKind ν .pbch = 432 := by
  decide +kernel

/-- Every resource element of the block is assigned. -/
theorem ssb_total : ∀ ν ∈ [0, 1, 2, 3],
    countKind ν .pss + countKind ν .sss + countKind ν .zero + countKind ν .pbch +
      countKind ν .dmrs = 4 * 240 := by
  decide +kernel

/-- PSS, SSS and PBCH never overlap: each element has at most one kind (by construction
of `reKind`, a function); the guard bands of the PSS and SSS are zero. -/
theorem zero_guard : reKind 0 0 0 = some .zero ∧ reKind 0 0 55 = some .zero ∧
    reKind 0 0 56 = some .pss ∧ reKind 0 0 182 = some .pss ∧ reKind 0 0 183 = some .zero ∧
    reKind 0 2 48 = some .zero ∧ reKind 0 2 191 = some .zero ∧ reKind 0 2 56 = some .sss := by
  decide

/-! ## PBCH DM-RS sequence (7.4.3.1.3) -/

/-- `c_init = 2^11 (ī + 1)(⌊N_ID^cell / 4⌋ + 1) + 2^6 (ī + 1) + (N_ID^cell mod 4)`. -/
def pbchDmrsCinit (iBar cell : Nat) : Nat :=
  2 ^ 11 * (iBar + 1) * (cell / 4 + 1) + 2 ^ 6 * (iBar + 1) + cell % 4

/-- `ī`: for `L = 4`, `ī = i_SSB + 4 n_hf`; otherwise the three least significant
bits of the SS/PBCH block index. -/
def iBar (lMax iSsb nHf : Nat) : Nat := if lMax = 4 then iSsb % 4 + 4 * nHf else iSsb % 8

/-- `r(m) = 1/√2 (1 - 2c(2m)) + j 1/√2 (1 - 2c(2m + 1))`, as the QPSK point. -/
def pbchDmrs (cInit len : Nat) : List Pt :=
  let c := gold cInit (2 * len)
  (List.range len).map fun m => qpsk c[2 * m]! c[2 * m + 1]!

#guard (List.range 20).map (pss 0) == [1, -1, -1, 1, -1, -1, -1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1, -1, 1, -1]
#guard (List.range 20).map (pss 1) == [1, 1, 1, -1, -1, 1, 1, -1, 1, 1, 1, -1, 1, 1, 1, 1, 1, 1, -1, 1]
#guard (List.range 20).map (pss 2) == [-1, -1, -1, -1, -1, -1, 1, 1, 1, -1, -1, -1, 1, -1, -1, 1, 1, 1, -1, 1]
#guard (List.range 20).map (sss 0 0) == [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, 1, 1, 1, 1, 1, -1, 1, 1, 1]
#guard (List.range 20).map (sss 335 2) == [-1, 1, -1, -1, -1, -1, 1, 1, -1, 1, 1, -1, 1, -1, -1, 1, -1, -1, -1, -1]
#guard (List.range 20).map (sss 100 1) == [-1, 1, 1, -1, -1, -1, -1, -1, 1, -1, 1, 1, -1, 1, -1, 1, -1, 1, 1, 1]
#guard ((List.range 127).map (pss 0)).foldl (· + ·) 0 == -1
#guard ((List.range 127).map (sss 5 1)).foldl (· + ·) 0 == 15
#guard cellId 335 2 == 1007
#guard (pbchDmrs (pbchDmrsCinit 0 0) 144).length == 144

end FiveGLean.TS38211.Sync
