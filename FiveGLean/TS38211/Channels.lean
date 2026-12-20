/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.ModEq
import FiveGLean.TS38211.Modulation

/-!
# TS 38.211 clauses 6.1 to 6.3.1 and 7.1 to 7.3: shared channel processing

* Antenna port families (6.2, 7.2).
* Scrambling initialisation of PDSCH, PUSCH, PDCCH and PBCH.
* Modulation schemes allowed per channel (Tables 6.3.1.2-1, 7.3.1.2-1).
* Codeword to layer mapping (Table 7.3.1.3-1).
* PUSCH transform precoding size constraint.
* PDCCH: CCE and aggregation levels, REG bundles, CCE-to-REG mapping with the block interleaver.

The equations are not in the converted text (AMB-3850); the initialisation values
and the interleaver below are those of the specification.
-/

namespace FiveGLean.TS38211.Channels

open Modulation

/-! ## Antenna ports -/

/-- First antenna port number of each channel or signal family. -/
inductive PortFamily
  | pdsch | pdcch | csiRs | ssPbch | prs
  | ulDmrsPusch | srsPusch | pucch | prach
  deriving DecidableEq, Repr

@[req "REQ-38211-7.2-003" "REQ-38211-7.2-004" "REQ-38211-7.2-005" "REQ-38211-7.2-006"]
def PortFamily.firstPortDl : PortFamily → Option Nat
  | .pdsch => some 1000
  | .pdcch => some 2000
  | .csiRs => some 3000
  | .ssPbch => some 4000
  | _ => none

@[req "REQ-38211-6.2-003" "REQ-38211-6.2-004" "REQ-38211-6.2-005" "REQ-38211-6.2-006"]
def PortFamily.firstPortUl : PortFamily → Option Nat
  | .ulDmrsPusch => some 0
  | .srsPusch => some 1000
  | .pucch => some 2000
  | .prach => some 4000
  | _ => none

@[req "REQ-38211-7.2-007"]
def prsFirstPort : Nat := 5000

/-- Downlink and uplink families never share a port number except by design: within
the downlink the starting ports are pairwise distinct. -/
theorem dl_ports_distinct :
    [PortFamily.pdsch, .pdcch, .csiRs, .ssPbch].map PortFamily.firstPortDl
      |>.Nodup := by decide

/-! ## Scrambling initialisation -/

/-- PDSCH: `c_init = n_RNTI · 2^15 + q · 2^14 + n_ID`, `q` the codeword index. -/
@[req "REQ-38211-7.3.1.1-003" "REQ-38211-7.3.1.1-005" "REQ-38211-7.3.1.1-015"]
def pdschCinit (nRnti q nId : Nat) : Nat := nRnti * 2 ^ 15 + q * 2 ^ 14 + nId

/-- PUSCH: `c_init = n_RNTI · 2^15 + n_ID` (one codeword); msgA PUSCH uses
`n_RNTI = RA-RNTI` and `n_ID` of `msgA-DataScramblingIndex`. -/
@[req "REQ-38211-6.3.1.1-015" "REQ-38211-6.3.1.1-016" "REQ-38211-6.3.1.1-021"]
def puschCinit (nRnti nId : Nat) : Nat := nRnti * 2 ^ 15 + nId

/-- PDCCH: `c_init = (n_RNTI · 2^16 + n_ID) mod 2^31`. -/
@[req "REQ-38211-7.3.2.3-001" "REQ-38211-7.3.2.3-003" "REQ-38211-7.3.2.3-008"]
def pdcchCinit (nRnti nId : Nat) : Nat := (nRnti * 2 ^ 16 + nId) % 2 ^ 31

/-- PBCH: `c_init = N_ID^cell` at the start of each SS/PBCH block. -/
@[req "REQ-38211-7.3.3.1-001" "REQ-38211-7.3.3.1-003"]
def pbchCinit (cellId : Nat) : Nat := cellId

/-- PBCH scrambling uses the bits of the Gold sequence starting at `v · M`, where
`v` is the 2 (for `L = 4`) or 3 (for `L = 8`, `64`) least significant bits of the
candidate SS/PBCH block index. -/
@[req "REQ-38211-7.3.3.1-004" "REQ-38211-7.3.3.1-005" "REQ-38211-7.3.3.1-006"]
def pbchV (lMax iSsb : Nat) : Option Nat :=
  if lMax = 4 then some (iSsb % 4) else if lMax = 8 ∨ lMax = 64 then some (iSsb % 8) else none

/-- The `n_ID` of the PDSCH is a 10 bit value and `n_RNTI` a 16 bit value: the
three fields of `pdschCinit` do not overlap, so the initialisation is below `2^31`. -/
theorem pdschCinit_lt (nRnti q nId : Nat) (h1 : nRnti < 65536) (h2 : q < 2) (h3 : nId < 1024) :
    pdschCinit nRnti q nId < 2147483648 := by
  unfold pdschCinit
  have e1 : (2 : Nat) ^ 15 = 32768 := rfl
  have e2 : (2 : Nat) ^ 14 = 16384 := rfl
  rw [e1, e2]
  have : nRnti * 32768 ≤ 65535 * 32768 := Nat.mul_le_mul_right _ (by omega)
  have : q * 16384 ≤ 16384 := by
    calc q * 16384 ≤ 1 * 16384 := Nat.mul_le_mul_right _ (by omega)
      _ = 16384 := by omega
  omega

/-- The three fields can be read back: the initialisation is injective. -/
theorem pdschCinit_inj (a q b a' q' b' : Nat) (hq : q < 2) (hq' : q' < 2) (hb : b < 1024)
    (hb' : b' < 1024) (h : pdschCinit a q b = pdschCinit a' q' b') : a = a' ∧ q = q' ∧ b = b' := by
  unfold pdschCinit at h
  have e1 : (2 : Nat) ^ 15 = 32768 := rfl
  have e2 : (2 : Nat) ^ 14 = 16384 := rfl
  rw [e1, e2] at h
  have hq1 : q * 16384 ≤ 16384 := by
    calc q * 16384 ≤ 1 * 16384 := Nat.mul_le_mul_right _ (by omega)
      _ = 16384 := by omega
  have hq2 : q' * 16384 ≤ 16384 := by
    calc q' * 16384 ≤ 1 * 16384 := Nat.mul_le_mul_right _ (by omega)
      _ = 16384 := by omega
  have ha : a = a' := by
    rcases Nat.lt_trichotomy a a' with hl | he | hg
    · have : (a + 1) * 32768 ≤ a' * 32768 := Nat.mul_le_mul_right _ hl
      omega
    · exact he
    · have : (a' + 1) * 32768 ≤ a * 32768 := Nat.mul_le_mul_right _ hg
      omega
  subst ha
  obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
  all_goals obtain rfl | rfl : q' = 0 ∨ q' = 1 := by omega
  all_goals omega

/-! ## Modulation schemes per channel -/

/-- Table 7.3.1.2-1: PDSCH modulation orders. -/
@[req "REQ-38211-7.3.1.2-004" "REQ-38211-7.3.1.2-005" "REQ-38211-7.3.1.2-006" "REQ-38211-7.3.1.2-007"]
def pdschSchemes : List Scheme := [.qpsk, .qam16, .qam64, .qam256]

@[req "REQ-38211-7.3.1.2-008"]
def pdschSchemes1024 : List Scheme := [.qam1024]

/-- Table 6.3.1.2-1: PUSCH without transform precoding. -/
@[req "REQ-38211-6.3.1.2-006" "REQ-38211-6.3.1.2-007" "REQ-38211-6.3.1.2-008" "REQ-38211-6.3.1.2-009"]
def puschSchemes : List Scheme := [.qpsk, .qam16, .qam64, .qam256]

/-- Table 6.3.1.2-1: PUSCH with transform precoding adds π/2-BPSK. -/
@[req "REQ-38211-6.3.1.2-005"]
def puschSchemesTp : List Scheme := .piHalfBpsk :: puschSchemes

/-- Modulation orders of Table 7.3.1.2-1. -/
theorem pdsch_orders : (pdschSchemes ++ pdschSchemes1024).map Scheme.bits = [2, 4, 6, 8, 10] := by decide

theorem pusch_tp_orders : puschSchemesTp.map Scheme.bits = [1, 2, 4, 6, 8] := by decide

/-- PDCCH and PBCH are QPSK modulated. -/
@[req "REQ-38211-7.3.2.4-001" "REQ-38211-7.3.3.2-001"]
def controlScheme : Scheme := .qpsk

/-! ## Codeword to layer mapping (Table 7.3.1.3-1) -/

/-- `x^{(i)}(n) = d(ν n + i)` for layer `i < ν`. -/
def layerOf {α : Type} [Inhabited α] (ν : Nat) (cw : List α) (i : Nat) : List α :=
  (List.range (cw.length / ν)).map fun n => cw[ν * n + i]!

/-- All `ν` layers of one codeword. -/
def layerMapCw {α : Type} [Inhabited α] (ν : Nat) (cw : List α) : List (List α) :=
  (List.range ν).map (layerOf ν cw)

/-- Number of codewords and layers per codeword for `υ` layers (1 to 8). -/
@[req "REQ-38211-7.3.1.3-005" "REQ-38211-7.3.1.3-006" "REQ-38211-7.3.1.3-007" "REQ-38211-7.3.1.3-008"]
def layersPerCwLow (nl : Nat) : Option (Nat × Nat) :=
  if 1 ≤ nl ∧ nl ≤ 4 then some (nl, 0) else none

@[req "REQ-38211-7.3.1.3-009" "REQ-38211-7.3.1.3-010" "REQ-38211-7.3.1.3-011" "REQ-38211-7.3.1.3-012"]
def layersPerCwHigh (nl : Nat) : Option (Nat × Nat) :=
  if 5 ≤ nl ∧ nl ≤ 8 then some (nl / 2, nl - nl / 2) else none

/-- Codeword-to-layer mapping: one codeword for 1 to 4 layers, two for 5 to 8. -/
@[req "REQ-38211-7.3.1.3-001" "REQ-38211-7.3.1.3-002"]
def layerMap {α : Type} [Inhabited α] (nl : Nat) (cw0 cw1 : List α) : Option (List (List α)) :=
  match layersPerCwLow nl, layersPerCwHigh nl with
  | some (ν, _), _ =>
      if cw1 = [] ∧ cw0.length % ν = 0 then some (layerMapCw ν cw0) else none
  | none, some (ν0, ν1) =>
      if cw0.length % ν0 = 0 ∧ cw1.length % ν1 = 0 ∧ cw0.length / ν0 = cw1.length / ν1 then
        some (layerMapCw ν0 cw0 ++ layerMapCw ν1 cw1)
      else none
  | none, none => none

theorem layerMap_none_zero {α : Type} [Inhabited α] (cw0 cw1 : List α) :
    layerMap 0 cw0 cw1 = none := by simp [layerMap, layersPerCwLow, layersPerCwHigh]

/-- Every layer has the same length `M_layer`. -/
theorem layerOf_length {α : Type} [Inhabited α] (ν : Nat) (cw : List α) (i : Nat) :
    (layerOf ν cw i).length = cw.length / ν := by simp [layerOf]

/-- Inverse: interleave the layers back into the codeword. -/
def layerUnmap {α : Type} [Inhabited α] (ν : Nat) (ls : List (List α)) : List α :=
  (List.range (ν * ((ls.head?.map List.length).getD 0))).map fun k => (ls[k % ν]!)[k / ν]!

/-- The mapping is invertible for every valid codeword length. -/
theorem layer_roundtrip {α : Type} [Inhabited α] (ν : Nat) (hν : 0 < ν) (cw : List α)
    (h : cw.length % ν = 0) : layerUnmap ν (layerMapCw ν cw) = cw := by
  have hlen : ν * (cw.length / ν) = cw.length := by
    have := Nat.div_add_mod cw.length ν; omega
  have hhead : ((layerMapCw ν cw).head?.map List.length).getD 0 = cw.length / ν := by
    obtain ⟨k, rfl⟩ : ∃ k, ν = k + 1 := ⟨ν - 1, by omega⟩
    simp [layerMapCw, List.range_succ_eq_map, layerOf]
  apply List.ext_getElem
  · simp [layerUnmap, hhead, hlen]
  · intro k h1 h2
    simp only [layerUnmap, hhead, hlen, List.getElem_map, List.getElem_range]
    have hk : k % ν < ν := Nat.mod_lt _ hν
    have hj : k / ν < cw.length / ν := by
      rw [Nat.div_lt_iff_lt_mul hν]; simpa [Nat.mul_comm, hlen] using h2
    have e1 : (layerMapCw ν cw)[k % ν]! = layerOf ν cw (k % ν) := by
      simp [layerMapCw, getElem!_pos, hk]
    rw [e1]
    have e2 : (layerOf ν cw (k % ν))[k / ν]! = cw[ν * (k / ν) + k % ν]! := by
      simp [layerOf, getElem!_pos, hj]
    rw [e2]
    have : ν * (k / ν) + k % ν = k := Nat.div_add_mod k ν
    rw [this]
    simp [getElem!_pos, h2]

/-! ## PUSCH transform precoding size (6.3.1.4) -/

/-- `M_RB^PUSCH = 2^α2 · 3^α3 · 5^α5` for non-negative integers. -/
@[req "REQ-38211-6.3.1.4-010" "REQ-38211-6.3.1.4-011"]
def tpRbValid (m : Nat) : Bool :=
  0 < m && (let rec go : Nat → Nat → Nat
      | 0, n => n
      | f + 1, n => if n % 2 = 0 then go f (n / 2) else if n % 3 = 0 then go f (n / 3)
          else if n % 5 = 0 then go f (n / 5) else n
    go m m) == 1

/-- DFT size in subcarriers. -/
def tpDftSize (mRb : Nat) : Nat := mRb * 12

/-! ## PDCCH: CCE, REG bundles, interleaver (7.3.2.1, 7.3.2.2) -/

/-- Table 7.3.2.1-1: aggregation level `L` equals the number of CCEs. -/
@[req "REQ-38211-7.3.2.1-004" "REQ-38211-7.3.2.1-005" "REQ-38211-7.3.2.1-006" "REQ-38211-7.3.2.1-007"]
def aggregationLevels : List Nat := [1, 2, 4, 8, 16]

/-- The 16 CCE level of Table 7.3.2.1-1. -/
@[req "REQ-38211-7.3.2.1-008"]
def maxAggregationLevel : Nat := 16

/-- A CCE consists of 6 REGs; a REG is one resource block during one OFDM symbol. -/
@[req "REQ-38211-7.3.2.2-002"]
def regsPerCce : Nat := 6

/-- CORESET: `N_RB` resource blocks, `N_symb` symbols (1 to 3). Number of REGs. -/
@[req "REQ-38211-7.3.2.2-001" "REQ-38211-7.3.2.2-003"]
def coresetRegs (nRb nSym : Nat) : Nat := nRb * nSym

/-- REG number of resource block `rb` and symbol `l` (time-first numbering). -/
def regIndex (nSym rb l : Nat) : Nat := rb * nSym + l

/-- Number of REG bundles `B = N_REG / L`. -/
@[req "REQ-38211-7.3.2.2-007"]
def regBundleCount (nReg bundleSize : Nat) : Nat := nReg / bundleSize

/-- The block interleaver `f(x) = (r C + c + n_shift) mod (N_REG / L)` with
`x = c R + r`, `r = 0 .. R-1`, `c = 0 .. C-1` and `C = N_REG / (L R)`. -/
@[req "REQ-38211-7.3.2.2-008" "REQ-38211-7.3.2.2-010" "REQ-38211-7.3.2.2-011" "REQ-38211-7.3.2.2-012"]
def reggInterleave (nReg bundleSize rr nShift x : Nat) : Nat :=
  let b := nReg / bundleSize
  let c := b / rr
  let col := x / rr
  let row := x % rr
  (row * c + col + nShift) % b

/-- Non-interleaved mapping: `f(x) = x`. -/
@[req "REQ-38211-7.3.2.2-009"]
def regNonInterleaved (x : Nat) : Nat := x

/-- REG bundles of CCE `j`: `f(6 j / L + k)` for `k = 0 .. 6/L - 1`. -/
@[req "REQ-38211-7.3.2.2-008"]
def cceBundles (f : Nat → Nat) (bundleSize j : Nat) : List Nat :=
  (List.range (6 / bundleSize)).map fun k => f (6 * j / bundleSize + k)

/-- Configurations where `N_REG / (L R)` is not an integer are not valid. -/
@[req "REQ-38211-7.3.2.2-013"]
def interleaverValid (nReg bundleSize rr : Nat) : Bool :=
  0 < bundleSize && 0 < rr && nReg % bundleSize = 0 && (nReg / bundleSize) % rr = 0

/-- For a valid configuration the interleaver is injective on `0 .. B-1`. -/
theorem interleave_injective (nReg bundleSize rr nShift x y : Nat)
    (hv : interleaverValid nReg bundleSize rr = true)
    (hx : x < nReg / bundleSize) (hy : y < nReg / bundleSize)
    (h : reggInterleave nReg bundleSize rr nShift x = reggInterleave nReg bundleSize rr nShift y) :
    x = y := by
  unfold interleaverValid at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨hb, hr⟩, _⟩, hd⟩ := hv
  unfold reggInterleave at h
  generalize nReg / bundleSize = b at *
  obtain ⟨c, rfl⟩ : ∃ c, b = rr * c := ⟨b / rr, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)).symm⟩
  have hc : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · subst h0; simp at hx
    · exact h0
  dsimp only at h
  rw [Nat.mul_div_cancel_left _ hr] at h
  have bound : ∀ z, z < rr * c → z % rr * c + z / rr < rr * c := by
    intro z hz
    have h1 : z % rr + 1 ≤ rr := Nat.mod_lt _ hr
    have h2 : z / rr < c := by rw [Nat.div_lt_iff_lt_mul hr]; simpa [Nat.mul_comm] using hz
    have : (z % rr + 1) * c ≤ rr * c := Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul] at this; omega
  have bx := bound x hx
  have by' := bound y hy
  have hm : x % rr * c + x / rr = y % rr * c + y / rr := by
    have h' := Nat.ModEq.add_right_cancel' nShift (show Nat.ModEq (rr * c) (x % rr * c + x / rr + nShift) (y % rr * c + y / rr + nShift) from h)
    exact Nat.ModEq.eq_of_lt_of_lt h' bx by'
  have hcx : x / rr < c := by rw [Nat.div_lt_iff_lt_mul hr]; simpa [Nat.mul_comm] using hx
  have hcy : y / rr < c := by rw [Nat.div_lt_iff_lt_mul hr]; simpa [Nat.mul_comm] using hy
  have q1 : (x % rr * c + x / rr) / c = x % rr := by
    rw [Nat.mul_comm, Nat.mul_add_div hc, Nat.div_eq_of_lt hcx]; simp
  have q2 : (y % rr * c + y / rr) / c = y % rr := by
    rw [Nat.mul_comm, Nat.mul_add_div hc, Nat.div_eq_of_lt hcy]; simp
  have r1 : (x % rr * c + x / rr) % c = x / rr := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hcx]
  have r2 : (y % rr * c + y / rr) % c = y / rr := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hcy]
  have hrow : x % rr = y % rr := by rw [← q1, ← q2, hm]
  have hcol : x / rr = y / rr := by rw [← r1, ← r2, hm]
  have := Nat.div_add_mod x rr
  have := Nat.div_add_mod y rr
  rw [hrow, hcol] at *
  omega

-- Tests.
#guard (List.range 12).map (reggInterleave 12 1 2 0) = [0, 6, 1, 7, 2, 8, 3, 9, 4, 10, 5, 11]
#guard (((List.range 12).map (reggInterleave 12 1 2 0)).toArray.qsort (· < ·)).toList == List.range 12
#guard (((List.range 12).map (reggInterleave 12 1 3 5)).toArray.qsort (· < ·)).toList == List.range 12
#guard cceBundles (reggInterleave 48 6 2 0) 6 3 == [5]
#guard pdschCinit 0x1234 1 55 = 0x1234 * 32768 + 16384 + 55
#guard pdcchCinit 0xFFFF 1023 = (0xFFFF * 65536 + 1023) % 2147483648
#guard tpRbValid 1 && tpRbValid 6 && tpRbValid 25 && tpRbValid 50 && !tpRbValid 7 && !tpRbValid 0
#guard layerMap 2 [1, 2, 3, 4] ([] : List Nat) = some [[1, 3], [2, 4]]
#guard layerMap 5 [1, 2, 3, 4] [5, 6, 7, 8, 9, 10] = some [[1, 3], [2, 4], [5, 8], [6, 9], [7, 10]]
#guard (layerMap 5 [1, 2, 3, 4] [5, 6, 7, 8, 9]).isNone

end FiveGLean.TS38211.Channels
