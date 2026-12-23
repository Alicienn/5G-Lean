/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38212.Dci11

/-!
# TS 38.212 clause 7.3.1.2.3: the compact downlink DCI format 1_2

Every optional field of format 1_2 has a configurable width, possibly zero. Theorems: a
granularity of `K2` resource block groups never widens the frequency field, the 1-bit redundancy
version table is a restriction of the 2-bit one, and for every valid configuration the payload is
at most 76 bits more than the frequency field and at least 9 bits more.

Not covered here: the padding between search spaces and between cells.
-/

namespace FiveGLean.TS38212.Dci12

open FiveGLean.TS38212.Fallback (clog fdraBits)
open FiveGLean.TS38212.Multicast (Allocation fdra42)
open FiveGLean.TS38212.Dci11 (bwpBits bwpBits_le_two flag)
open FiveGLean.TS38214.Csi (ceilLog2_mono)

/-! ## Frequency domain resource assignment with a granularity -/

/-- `N_RBG,K`: the number of groups of `k` resource blocks of a bandwidth part of `nRB` blocks
starting at common resource block `start` (`K2` in format 1_2, `K1` in format 0_2; 1 when the
granularity is not configured). -/
@[req "REQ-38212-7.3.1.2.3-015"]
def nRbgK (nRB start k : Nat) : Nat := (nRB + start % k + (k - 1)) / k

theorem nRbgK_one (nRB start : Nat) : nRbgK nRB start 1 = nRB := by
  simp [nRbgK, Nat.mod_one]

/-- A granularity never gives more groups than there are resource blocks. -/
theorem nRbgK_le (nRB start k : Nat) (hk : 1 ≤ k) (hn : 1 ≤ nRB) : nRbgK nRB start k ≤ nRB := by
  have hmod : start % k < k := Nat.mod_lt _ hk
  have h : nRB + k ≤ nRB * k + 1 := by
    obtain ⟨a, rfl⟩ : ∃ a, nRB = a + 1 := ⟨nRB - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, k = b + 1 := ⟨k - 1, by omega⟩
    have : (a + 1) * (b + 1) = a * b + a + b + 1 := by
      rw [Nat.add_mul, Nat.mul_add]; omega
    omega
  unfold nRbgK
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hk, Nat.succ_mul]
  omega

/-- The width of the frequency field: resource allocation type 0, type 1 or dynamic switching,
with type 1 counted in groups of `k` blocks. -/
@[req "REQ-38212-7.3.1.2.3-013" "REQ-38212-7.3.1.2.3-016" "REQ-38212-7.3.1.2.3-017"]
def freqBits (a : Allocation) (nRB start k nRBG : Nat) : Nat := fdra42 a (nRbgK nRB start k) nRBG

/-- The granularity never widens the frequency field. -/
theorem freqBits_le (a : Allocation) (nRB start k nRBG : Nat) (hk : 1 ≤ k) (hn : 1 ≤ nRB) :
    freqBits a nRB start k nRBG ≤ fdra42 a nRB nRBG := by
  have h : fdraBits (nRbgK nRB start k) ≤ fdraBits nRB := by
    have hle := nRbgK_le nRB start k hk hn
    exact ceilLog2_mono (Nat.div_le_div_right (Nat.mul_le_mul hle (by omega)))
  unfold freqBits
  cases a <;> simp only [fdra42] <;> omega

/-! ## Redundancy version -/

/-- Table 7.3.1.2.3-1: the redundancy version of the 1-bit field. -/
@[req "REQ-38212-7.3.1.2.3-033" "REQ-38212-7.3.1.2.3-117" "REQ-38212-7.3.1.2.3-118"
  "REQ-38212-7.3.1.2.3-119"]
def rvOneBit : List Nat := [0, 3]

/-- The redundancy version applied for field value `v` of a field of `bits` bits. -/
@[req "REQ-38212-7.3.1.2.3-031" "REQ-38212-7.3.1.2.3-032" "REQ-38212-7.3.1.2.3-034"]
def rvOf (bits v : Nat) : Nat :=
  if bits = 0 then 0 else if bits = 1 then rvOneBit.getD v 0 else v

/-- The 1-bit field selects redundancy versions that the 2-bit field also has. -/
theorem rvOf_one_bit_is_two_bit : ∀ v ∈ [0, 1], ∃ w ∈ [0, 1, 2, 3], rvOf 1 v = rvOf 2 w := by
  decide

/-! ## Fields shared with format 0_2 -/

/-- PDCCH monitoring adaptation indication for `durations` configured skipping durations and
`groups` configured search space set groups (`0`, `2` or `3`). -/
@[req "REQ-38212-7.3.1.2.3-096" "REQ-38212-7.3.1.2.3-097" "REQ-38212-7.3.1.2.3-099"
  "REQ-38212-7.3.1.2.3-100"]
def adaptationBits (durations groups : Nat) : Nat :=
  if durations = 0 ∧ groups = 0 then 0
  else if groups = 0 then (if durations = 1 then 1 else 2)
  else if durations = 0 then (if groups ≤ 2 then 1 else 2)
  else 2

@[req "REQ-38212-7.3.1.2.3-094" "REQ-38212-7.3.1.2.3-095" "REQ-38212-7.3.1.2.3-098"
  "REQ-38212-7.3.1.2.3-101"]
theorem adaptationBits_le (durations groups : Nat) : adaptationBits durations groups ≤ 2 := by
  unfold adaptationBits
  (repeat' split) <;> omega

/-- SRS request: `param` is `srs-RequestDCI-1-2` or `-0-2` (`0` when not configured), `sul`
whether a supplementary uplink is configured. -/
@[req "REQ-38212-7.3.1.2.3-083" "REQ-38212-7.3.1.2.3-084" "REQ-38212-7.3.1.2.3-085"
  "REQ-38212-7.3.1.2.3-086"]
def srsRequestBits (param : Fin 3) (sul : Bool) : Nat :=
  if param.val = 0 then 0 else param.val + flag sul

@[req "REQ-38212-7.3.1.2.3-081" "REQ-38212-7.3.1.2.3-082"]
theorem srsRequestBits_le (param : Fin 3) (sul : Bool) : srsRequestBits param sul ≤ 3 := by
  revert param sul; decide

/-! ## The fields -/

/-- The configuration that the size of format 1_2 depends on. -/
structure Cfg where
  carrierBits : Fin 4
  nBwpRrc : Nat
  alloc : Allocation
  nRB : Nat
  start : Nat
  granularity : Nat
  nRBG : Nat
  nTimeDomain : Nat
  vrbInterleaver : Bool
  dynamicBundling : Bool
  rateMatchGroups : Fin 3
  nZpSets : Nat
  rvBits : Fin 3
  harqBits : Fin 6
  daiConfigured : Bool
  daiParamBits : Nat
  daiDynamic : Bool
  multiCell : Bool
  jointTwoPools : Bool
  secondTpc : Bool
  pucchResourceBits : Fin 4
  nHarqTimings : Nat
  oneShot : Bool
  nEnhType3 : Nat
  harqRetx : Bool
  portsPresent : Bool
  portBitsA : Nat
  portBitsB : Nat
  tciBits : Fin 4
  tciSelection : Bool
  srsParam : Fin 3
  sul : Bool
  srsOffsets : Nat
  dmrsInit : Bool
  priority : Bool
  skippingDurations : Nat
  searchSpaceGroups : Nat
  nAccess : Nat
  pucchCell : Bool
  mgCancellation : Bool

/-- The downlink assignment index: the configured width, or four bits (counter and total) with a
dynamic codebook over several cells or two CORESET pools with joint feedback. -/
@[req "REQ-38212-7.3.1.2.3-039" "REQ-38212-7.3.1.2.3-040" "REQ-38212-7.3.1.2.3-041"
  "REQ-38212-7.3.1.2.3-042"]
def Cfg.daiBits (c : Cfg) : Nat :=
  if !c.daiConfigured then 0
  else if c.daiDynamic && (c.multiCell || c.jointTwoPools) then 4
  else c.daiParamBits

/-- The antenna port field takes the larger width of the two mapping types; the shorter one is
padded with zeros. -/
@[req "REQ-38212-7.3.1.2.3-067" "REQ-38212-7.3.1.2.3-068"]
def Cfg.portBits (c : Cfg) : Nat := if c.portsPresent then max c.portBitsA c.portBitsB else 0

/-- Identifier, carrier, bandwidth part, time, VRB mapping, bundling, rate matching and ZP CSI-RS
trigger; the frequency field is separate. -/
@[req "REQ-38212-7.3.1.2.3-003" "REQ-38212-7.3.1.2.3-005" "REQ-38212-7.3.1.2.3-020"
  "REQ-38212-7.3.1.2.3-027"]
def Cfg.head (c : Cfg) : List Nat :=
  [1, c.carrierBits.val, bwpBits c.nBwpRrc, clog c.nTimeDomain,
   if c.alloc ≠ .type0 ∧ c.vrbInterleaver = true then 1 else 0, flag c.dynamicBundling,
   c.rateMatchGroups.val, clog (c.nZpSets + 1)]

/-- MCS, NDI, RV, HARQ process, assignment index, power commands and PUCCH fields. -/
@[req "REQ-38212-7.3.1.2.3-029" "REQ-38212-7.3.1.2.3-035" "REQ-38212-7.3.1.2.3-048"
  "REQ-38212-7.3.1.2.3-052"]
def Cfg.harq (c : Cfg) : List Nat :=
  [5, 1, c.rvBits.val, c.harqBits.val, c.daiBits, 2, if c.secondTpc then 2 else 0,
   c.pucchResourceBits.val, clog c.nHarqTimings, flag c.oneShot, clog c.nEnhType3,
   flag c.harqRetx]

/-- Antenna ports to the measurement gap cancellation. -/
@[req "REQ-38212-7.3.1.2.3-080" "REQ-38212-7.3.1.2.3-087" "REQ-38212-7.3.1.2.3-103"
  "REQ-38212-7.3.1.2.3-110"]
def Cfg.tail (c : Cfg) : List Nat :=
  [c.portBits, c.tciBits.val, if c.tciSelection then 2 else 0, srsRequestBits c.srsParam c.sul,
   clog c.srsOffsets, flag c.dmrsInit, flag c.priority,
   adaptationBits c.skippingDurations c.searchSpaceGroups, clog c.nAccess, flag c.pucchCell,
   flag c.mgCancellation]

def Cfg.freq (c : Cfg) : Nat := freqBits c.alloc c.nRB c.start c.granularity c.nRBG

/-- The number of information bits of format 1_2, before any zero padding. -/
def Cfg.size (c : Cfg) : Nat := c.head.sum + c.freq + c.harq.sum + c.tail.sum

/-- The limits on the configured list lengths that bound the field widths. -/
@[req "REQ-38212-7.3.1.2.3-026" "REQ-38212-7.3.1.2.3-049" "REQ-38212-7.3.1.2.3-059"
  "REQ-38212-7.3.1.2.3-066"]
structure Cfg.Valid (c : Cfg) : Prop where
  bwp : c.nBwpRrc ≤ 4
  timeDomain : c.nTimeDomain ≤ 16
  zpSets : c.nZpSets ≤ 3
  daiParam : c.daiParamBits ≤ 4
  harqTimings : c.nHarqTimings ≤ 8
  enhType3 : c.nEnhType3 ≤ 8
  portsA : c.portBitsA ≤ 8
  portsB : c.portBitsB ≤ 8
  offsets : c.srsOffsets ≤ 4
  access : c.nAccess ≤ 16

theorem clog_le {n b : Nat} (h : n ≤ 2 ^ b) : clog n ≤ b := by
  change FiveGLean.TS38214.Csi.ceilLog2 n ≤ b
  unfold FiveGLean.TS38214.Csi.ceilLog2
  split
  · omega
  · have : (n - 1).log2 < b := (Nat.log2_lt (by omega)).2 (by omega)
    omega

theorem flag_le (b : Bool) : flag b ≤ 1 := by cases b <;> decide

/-- Format 1_2 has at least 9 and at most 76 information bits besides the frequency field. -/
theorem size_bounds (c : Cfg) (h : c.Valid) : c.freq + 9 ≤ c.size ∧ c.size ≤ c.freq + 76 := by
  have hbwp : bwpBits c.nBwpRrc ≤ 2 := by
    refine bwpBits_le_two _ ?_
    have := h.bwp
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have htd : clog c.nTimeDomain ≤ 4 := clog_le h.timeDomain
  have hzp : clog (c.nZpSets + 1) ≤ 2 := clog_le (by have := h.zpSets; omega)
  have hht : clog c.nHarqTimings ≤ 3 := clog_le h.harqTimings
  have hcb : clog c.nEnhType3 ≤ 3 := clog_le h.enhType3
  have hoff : clog c.srsOffsets ≤ 2 := clog_le h.offsets
  have hacc : clog c.nAccess ≤ 4 := clog_le h.access
  have hdai : c.daiBits ≤ 4 := by
    have := h.daiParam
    unfold Cfg.daiBits
    (repeat' split) <;> omega
  have hport : c.portBits ≤ 8 := by
    have := h.portsA
    have := h.portsB
    unfold Cfg.portBits
    split <;> omega
  have hsrs := srsRequestBits_le c.srsParam c.sul
  have had := adaptationBits_le c.skippingDurations c.searchSpaceGroups
  have hcar := c.carrierBits.isLt
  have hrm := c.rateMatchGroups.isLt
  have hrv := c.rvBits.isLt
  have hharq := c.harqBits.isLt
  have hpr := c.pucchResourceBits.isLt
  have htci := c.tciBits.isLt
  have hvrb : (if c.alloc ≠ .type0 ∧ c.vrbInterleaver = true then 1 else 0) ≤ 1 := by
    split <;> omega
  have htpc : (if c.secondTpc then 2 else 0) ≤ 2 := by split <;> omega
  have hsel : (if c.tciSelection then 2 else 0) ≤ 2 := by split <;> omega
  have f1 := flag_le c.dynamicBundling
  have f2 := flag_le c.oneShot
  have f3 := flag_le c.harqRetx
  have f4 := flag_le c.dmrsInit
  have f5 := flag_le c.priority
  have f6 := flag_le c.pucchCell
  have f7 := flag_le c.mgCancellation
  simp only [Cfg.size, Cfg.head, Cfg.harq, Cfg.tail, List.sum_cons, List.sum_nil]
  omega

end FiveGLean.TS38212.Dci12
