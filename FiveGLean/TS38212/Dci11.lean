/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38212.MulticastDci
import FiveGLean.TS38212.DlAntennaPorts

/-!
# TS 38.212 clause 7.3.1.2.2: the field widths of DCI format 1_1

The widths of the fields of format 1_1 as a function of the configuration. Theorems: the
bandwidth part indicator needs at most two bits, the downlink assignment index has the six
listed cases, and every downlink antenna port table gives a field of four to eight bits.

Not covered here: the values of the fields and the two sizes (single and multiple PDSCH) that
are padded to each other.
-/

namespace FiveGLean.TS38212.Dci11

open FiveGLean.TS38212.Fallback (clog)
open FiveGLean.TS38212.Multicast (Allocation fdra42)

/-! ## Bandwidth part indicator -/

/-- `n_BWP` for `n` UL or DL bandwidth parts configured by RRC besides the initial one. -/
@[req "REQ-38212-7.3.1.2.2-009" "REQ-38212-7.3.1.2.2-010"]
def nBwp (n : Nat) : Nat := if n ≤ 3 then n + 1 else n

@[req "REQ-38212-7.3.1.2.2-007" "REQ-38212-7.3.1.2.2-008"]
def bwpBits (n : Nat) : Nat := clog (nBwp n)

/-- With at most four configured bandwidth parts the indicator has at most two bits. -/
theorem bwpBits_le_two : ∀ n ∈ [0, 1, 2, 3, 4], bwpBits n ≤ 2 := by decide +kernel

/-! ## Downlink assignment index -/

/-- What decides the width of the downlink assignment index. -/
structure DaiCfg where
  /-- More than one serving cell in the downlink. -/
  multiCell : Bool
  /-- `nfi-TotalDAI-Included` is configured. -/
  nfiTotalDai : Bool
  /-- `pdsch-HARQ-ACK-Codebook = dynamic`. -/
  dynamic : Bool
  /-- `pdsch-HARQ-ACK-Codebook-r16 = enhancedDynamic`. -/
  enhancedDynamic : Bool
  /-- Two `coresetPoolIndex` values with `ackNackFeedbackMode = joint`. -/
  jointTwoPools : Bool
  deriving Repr, DecidableEq

@[req "REQ-38212-7.3.1.2.2-048" "REQ-38212-7.3.1.2.2-050" "REQ-38212-7.3.1.2.2-052"
  "REQ-38212-7.3.1.2.2-053"]
def daiBits (c : DaiCfg) : Nat :=
  if c.nfiTotalDai then (if c.multiCell then 6 else 4)
  else if c.multiCell then (if c.dynamic || c.enhancedDynamic then 4 else 0)
  else if c.dynamic && c.jointTwoPools then 4
  else if (c.dynamic || c.enhancedDynamic) && !c.jointTwoPools then 2
  else 0

@[req "REQ-38212-7.3.1.2.2-054" "REQ-38212-7.3.1.2.2-055"]
theorem daiBits_values (c : DaiCfg) : daiBits c ∈ [0, 2, 4, 6] := by
  rcases c with ⟨a, b, c, d, e⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-! ## The fields -/

/-- The configuration that the size of format 1_1 depends on. The bandwidth fields are those of
format 4_2 (`Multicast.fdra42`). -/
structure Cfg where
  carrierIndicator : Bool
  nBwpRrc : Nat
  alloc : Allocation
  nRB : Nat
  nRBG : Nat
  /-- Entries of the time domain allocation list in use. -/
  nTimeDomain : Nat
  vrbInterleaver : Bool
  dynamicBundling : Bool
  rateMatchGroups : Nat
  nZpSets : Nat
  /-- Largest number of PDSCHs of an entry (`1` without multi-PDSCH scheduling). -/
  maxPdsch : Nat
  twoCodewords : Bool
  harqFiveBits : Bool
  dai : DaiCfg
  secondTpc : Bool
  nHarqTimings : Nat
  oneShot : Bool
  /-- Entries of the enhanced type 3 codebook list when its DCI field is configured, else `0`. -/
  nEnhType3 : Nat
  enhancedDynamic : Bool
  harqRetx : Bool
  antennaPortBits : Nat
  tciPresent : Bool
  tciSelection : Bool
  sul : Bool
  srsOffsets : Nat
  cbgtiBits : Nat
  cbgfi : Bool
  priority : Bool
  /-- Entries of `ul-AccessConfigListDCI-1-1` when the field is present, else `0`. -/
  nAccess : Nat
  minSchedulingOffset : Bool
  dormancyGroups : Nat
  monitoringAdaptationBits : Nat
  pucchSCell : Bool
  coScheduledUe : Bool
  tpcSrs : Bool
  closedLoopSrs : Bool
  mgCancellation : Bool

/-- One bit when the parameter is configured. -/
def flag (b : Bool) : Nat := if b then 1 else 0

/-- Identifier, carrier, bandwidth part, frequency, time, VRB mapping, bundling, rate matching
and ZP CSI-RS trigger. -/
@[req "REQ-38212-7.3.1.2.2-003" "REQ-38212-7.3.1.2.2-005" "REQ-38212-7.3.1.2.2-030"
  "REQ-38212-7.3.1.2.2-032"]
def Cfg.head (c : Cfg) : List Nat :=
  [1, if c.carrierIndicator then 3 else 0, bwpBits c.nBwpRrc, fdra42 c.alloc c.nRB c.nRBG,
   clog c.nTimeDomain, if c.alloc ≠ .type0 ∧ c.vrbInterleaver = true then 1 else 0,
   flag c.dynamicBundling, c.rateMatchGroups, clog (c.nZpSets + 1)]

/-- MCS, NDI and RV of one transport block. -/
@[req "REQ-38212-7.3.1.2.2-034" "REQ-38212-7.3.1.2.2-035" "REQ-38212-7.3.1.2.2-037"
  "REQ-38212-7.3.1.2.2-038"]
def Cfg.transportBlock (c : Cfg) : List Nat :=
  [5, if c.maxPdsch ≤ 1 then 1 else c.maxPdsch, if c.maxPdsch ≤ 1 then 2 else c.maxPdsch]

/-- HARQ process, assignment index, PUCCH fields and HARQ-ACK codebook control. -/
@[req "REQ-38212-7.3.1.2.2-046" "REQ-38212-7.3.1.2.2-060" "REQ-38212-7.3.1.2.2-073"
  "REQ-38212-7.3.1.2.2-080"]
def Cfg.harq (c : Cfg) : List Nat :=
  [if c.harqFiveBits then 5 else 4, daiBits c.dai, 2, if c.secondTpc then 2 else 0, 3,
   clog c.nHarqTimings, flag c.oneShot, clog c.nEnhType3, flag c.enhancedDynamic,
   if c.enhancedDynamic then (if c.dai.nfiTotalDai then 2 else 1) else 0,
   flag c.enhancedDynamic, flag c.harqRetx]

/-- Antenna ports to the closed loop and measurement gap fields. -/
@[req "REQ-38212-7.3.1.2.2-102" "REQ-38212-7.3.1.2.2-106" "REQ-38212-7.3.1.2.2-113"
  "REQ-38212-7.3.1.2.2-143"]
def Cfg.tail (c : Cfg) : List Nat :=
  [c.antennaPortBits, if c.tciPresent then 3 else 0, if c.tciSelection then 2 else 0,
   if c.sul then 3 else 2, clog c.srsOffsets, c.cbgtiBits, flag c.cbgfi, 1, flag c.priority,
   clog c.nAccess, flag c.minSchedulingOffset, c.dormancyGroups, c.monitoringAdaptationBits,
   flag c.pucchSCell, if c.coScheduledUe then 3 else 0, if c.tpcSrs then 2 else 0,
   flag c.closedLoopSrs, flag c.mgCancellation]

/-- The fields of format 1_1 in order, before any zero padding. -/
@[req "REQ-38212-7.3.1.2.2-039" "REQ-38212-7.3.1.2.2-040"]
def Cfg.widths (c : Cfg) : List Nat :=
  c.head ++ c.transportBlock ++ (if c.twoCodewords then c.transportBlock else []) ++ c.harq ++
    c.tail

def Cfg.size (c : Cfg) : Nat := c.widths.sum

/-- A second codeword adds the fields of one transport block. -/
theorem size_two_codewords (c : Cfg) :
    Cfg.size { c with twoCodewords := true } =
      Cfg.size { c with twoCodewords := false } + c.transportBlock.sum := by
  have h1 : Cfg.head { c with twoCodewords := true } = c.head := rfl
  have h2 : Cfg.head { c with twoCodewords := false } = c.head := rfl
  have h3 : Cfg.transportBlock { c with twoCodewords := true } = c.transportBlock := rfl
  have h4 : Cfg.transportBlock { c with twoCodewords := false } = c.transportBlock := rfl
  have h5 : Cfg.harq { c with twoCodewords := true } = c.harq := rfl
  have h6 : Cfg.harq { c with twoCodewords := false } = c.harq := rfl
  have h7 : Cfg.tail { c with twoCodewords := true } = c.tail := rfl
  have h8 : Cfg.tail { c with twoCodewords := false } = c.tail := rfl
  simp only [Cfg.size, Cfg.widths, h1, h2, h3, h4, h5, h6, h7, h8, ite_true, Bool.false_eq_true,
    ite_false, List.append_nil, List.sum_append]
  omega

/-- A transport block takes 8 bits without multi-PDSCH scheduling. -/
theorem transportBlock_single (c : Cfg) (h : c.maxPdsch ≤ 1) : c.transportBlock.sum = 8 := by
  simp [Cfg.transportBlock, h]

/-! ## Antenna port field -/

/-- Every downlink antenna port table needs four to eight bits, the range of the
"Antenna port(s)" field. -/
@[req "REQ-38212-7.3.1.2.2-089"]
theorem antennaPort_field_range :
    ∀ t ∈ dlApTables, 4 ≤ clog t.size ∧ clog t.size ≤ 8 := by
  decide +kernel

end FiveGLean.TS38212.Dci11
