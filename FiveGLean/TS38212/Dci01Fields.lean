/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38212.Dci03

/-!
# TS 38.212 clause 7.3.1.1.2: the fields of DCI format 0_1

The width of every field of format 0_1 as a function of the configuration. Some fields depend on
the number of PUSCHs indicated by the time domain assignment, so the format has a single-PUSCH
and a multi-PUSCH layout, padded to the same size. Theorems: the padded size holds both layouts
and one of them fills it, and a second transport block adds 8 bits to either layout.

The precoding, SRS resource indicator, antenna port and PTRS widths are inputs; the first three
are checked against their tables in `Dci01`.
-/

namespace FiveGLean.TS38212.Dci01

open FiveGLean.TS38212.Fallback (clog)
open FiveGLean.TS38212.Dci11 (bwpBits flag)
open FiveGLean.TS38212.Dci12 (adaptationBits)
open FiveGLean.TS38212.Dci02 (Multicast daiWidths olpcBits)
open FiveGLean.TS38212.Dci03 (Frequency)

/-- The configuration that the size of format 0_1 depends on. -/
structure Cfg where
  carrierIndicator : Bool
  dfiFlag : Bool
  sulIndicator : Bool
  nBwpRrc : Nat
  freq : Frequency
  nTimeDomain : Nat
  hopping : Bool
  /-- Largest number of PUSCHs of an entry of the time domain list (`1` without multi-PUSCH
  scheduling). -/
  maxPusch : Nat
  /-- `maxRank` or `maxMIMO-Layers` larger than 4. -/
  twoCodewords : Bool
  transformIndicator : Bool
  harqFiveBits : Bool
  dai1Bits : Nat
  dai2Bits : Nat
  dai3Bits : Nat
  secondTpc : Bool
  twoSrsSets : Bool
  sriBits : Nat
  sri2Bits : Nat
  precodingBits : Nat
  precoding2Bits : Nat
  antennaPortBits : Nat
  sul : Bool
  srsOffsets : Nat
  csiRequestBits : Fin 7
  /-- CBGTI width, `0` when code block group transmission is not configured. -/
  cbgtiBits : Nat
  ptrsBits : Nat
  ptrs2Bits : Nat
  dynamicBeta : Bool
  dmrsInit : Bool
  nAccess : Nat
  olpcConfigured : Bool
  sriPresent : Bool
  olpcParam : Fin 2
  priority : Bool
  invalidSymbols : Bool
  minSchedulingOffset : Bool
  dormancyGroups : Nat
  /-- Sidelink assignment index width. -/
  sidelinkAssignment : Fin 3
  skippingDurations : Nat
  searchSpaceGroups : Nat
  mgCancellation : Bool

/-- Identifier, carrier, DFI flag, supplementary uplink, bandwidth part, frequency, time and
hopping. -/
@[req "REQ-38212-7.3.1.1.2-003" "REQ-38212-7.3.1.1.2-005" "REQ-38212-7.3.1.1.2-008"
  "REQ-38212-7.3.1.1.2-018"]
def Cfg.head (c : Cfg) : List Nat :=
  [1, if c.carrierIndicator then 3 else 0, flag c.dfiFlag, flag c.sulIndicator,
   bwpBits c.nBwpRrc, c.freq.bits, clog c.nTimeDomain, flag c.hopping]

/-- MCS, new data indicator and redundancy version of the transport blocks, when the indicated
number of PUSCHs is one (`multi = false`) or larger. -/
@[req "REQ-38212-7.3.1.1.2-054" "REQ-38212-7.3.1.1.2-056" "REQ-38212-7.3.1.1.2-057"
  "REQ-38212-7.3.1.1.2-059"]
def Cfg.transportBlocks (c : Cfg) (multi : Bool) : List Nat :=
  [5, if multi then c.maxPusch else 1, if multi then c.maxPusch else 2] ++
    if c.twoCodewords then [5, 1, 2] else [0, 0, 0]

/-- Transform precoder indicator, HARQ process, assignment indices, power commands and SRS
fields. -/
@[req "REQ-38212-7.3.1.1.2-064" "REQ-38212-7.3.1.1.2-067" "REQ-38212-7.3.1.1.2-083"
  "REQ-38212-7.3.1.1.2-085"]
def Cfg.control (c : Cfg) : List Nat :=
  [flag c.transformIndicator, if c.harqFiveBits then 5 else 4, c.dai1Bits, c.dai2Bits,
   c.dai3Bits, 2, if c.secondTpc then 2 else 0, if c.twoSrsSets then 2 else 0, c.sriBits,
   c.sri2Bits, c.precodingBits, c.precoding2Bits, c.antennaPortBits]

/-- The code block group bitmap, only for a single PUSCH. -/
@[req "REQ-38212-7.3.1.1.2-216"]
def Cfg.cbgti (c : Cfg) (multi : Bool) : Nat := if multi then 0 else c.cbgtiBits

/-- The UL-SCH indicator, only for a single PUSCH. -/
@[req "REQ-38212-7.3.1.1.2-246" "REQ-38212-7.3.1.1.2-247"]
def ulSchBits (multi : Bool) : Nat := if multi then 0 else 1

/-- SRS request to the measurement gap cancellation. -/
@[req "REQ-38212-7.3.1.1.2-210" "REQ-38212-7.3.1.1.2-215" "REQ-38212-7.3.1.1.2-241"
  "REQ-38212-7.3.1.1.2-267"]
def Cfg.tail (c : Cfg) (multi : Bool) : List Nat :=
  [if c.sul then 3 else 2, clog c.srsOffsets, c.csiRequestBits.val, c.cbgti multi, c.ptrsBits,
   c.ptrs2Bits, if c.dynamicBeta then 2 else 0, flag c.dmrsInit, ulSchBits multi,
   clog c.nAccess, olpcBits c.olpcConfigured c.sriPresent c.olpcParam, flag c.priority,
   flag c.invalidSymbols, flag c.minSchedulingOffset, c.dormancyGroups, c.sidelinkAssignment.val,
   adaptationBits c.skippingDurations c.searchSpaceGroups, flag c.mgCancellation]

/-- The information bits of one layout. -/
@[req "REQ-38212-7.3.1.1.2-001" "REQ-38212-7.3.1.1.2-017"]
def Cfg.layoutSize (c : Cfg) (multi : Bool) : Nat :=
  c.head.sum + (c.transportBlocks multi).sum + c.control.sum + (c.tail multi).sum

/-- The payload: the smaller layout is padded to the larger one. Without multi-PUSCH scheduling
there is only the single layout. -/
@[req "REQ-38212-7.3.1.1.2-285"]
def Cfg.size (c : Cfg) : Nat :=
  if c.maxPusch ≤ 1 then c.layoutSize false else max (c.layoutSize false) (c.layoutSize true)

theorem single_le_size (c : Cfg) : c.layoutSize false ≤ c.size := by
  unfold Cfg.size
  split
  · exact Nat.le_refl _
  · exact Nat.le_max_left ..

theorem multi_le_size (c : Cfg) (h : 1 < c.maxPusch) : c.layoutSize true ≤ c.size := by
  unfold Cfg.size
  split
  · omega
  · exact Nat.le_max_right ..

/-- No more zeros than needed are appended: one of the layouts fills the payload. -/
theorem size_attained (c : Cfg) : c.size = c.layoutSize false ∨ c.size = c.layoutSize true := by
  unfold Cfg.size
  split
  · exact .inl rfl
  · rcases Nat.le_total (c.layoutSize false) (c.layoutSize true) with h | h
    · exact .inr (Nat.max_eq_right h)
    · exact .inl (Nat.max_eq_left h)

/-- A second codeword adds 8 bits to either layout. -/
theorem layoutSize_two_codewords (c : Cfg) (multi : Bool) :
    Cfg.layoutSize { c with twoCodewords := true } multi =
      Cfg.layoutSize { c with twoCodewords := false } multi + 8 := by
  have h1 : Cfg.head { c with twoCodewords := true } = c.head := rfl
  have h2 : Cfg.head { c with twoCodewords := false } = c.head := rfl
  have h3 : Cfg.control { c with twoCodewords := true } = c.control := rfl
  have h4 : Cfg.control { c with twoCodewords := false } = c.control := rfl
  have h5 : Cfg.tail { c with twoCodewords := true } multi = c.tail multi := rfl
  have h6 : Cfg.tail { c with twoCodewords := false } multi = c.tail multi := rfl
  simp only [Cfg.layoutSize, Cfg.transportBlocks, h1, h2, h3, h4, h5, h6, ite_true,
    Bool.false_eq_true, ite_false, List.sum_append, List.sum_cons, List.sum_nil]
  omega

/-! ## CG downlink feedback information -/

/-- The fields of format 0_1 used for CG-DFI: identifier, carrier, DFI flag, the HARQ-ACK bitmap
(32 bits with 32 HARQ processes) and the power command; the remaining bits are zero. -/
@[req "REQ-38212-7.3.1.1.2-012" "REQ-38212-7.3.1.1.2-013" "REQ-38212-7.3.1.1.2-015"
  "REQ-38212-7.3.1.1.2-016"]
def Cfg.cgDfiWidths (c : Cfg) (harq32 : Bool) : List Nat :=
  [1, if c.carrierIndicator then 3 else 0, 1, if harq32 then 32 else 16, 2]

end FiveGLean.TS38212.Dci01
