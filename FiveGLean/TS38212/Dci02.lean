/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38212.Dci12
import FiveGLean.TS38212.Dci01
import Mathlib.Data.Nat.Choose.Basic

/-!
# TS 38.212 clause 7.3.1.1.3: the compact uplink DCI format 0_2

The field widths of format 0_2 that follow from the configuration. Theorems: the two hopping
offset bits fit in the type 1 frequency field as soon as there are two resource block groups, the
second SRS resource indicator is never wider than the first, the downlink assignment indices take
one to six bits, and every precoding width stated for format 0_2 agrees with the table it names.

The precoding and antenna port fields are taken as inputs of `Cfg`: their widths come from the
tables of clause 7.3.1.1.2.
-/

namespace FiveGLean.TS38212.Dci02

open FiveGLean.TS38212.Fallback (clog fdraBits)
open FiveGLean.TS38212.Multicast (Allocation)
open FiveGLean.TS38212.Dci11 (bwpBits flag)
open FiveGLean.TS38212.Dci12 (nRbgK freqBits adaptationBits srsRequestBits)
open FiveGLean.TS38212.Dci01 (hasWidths columnWidths)
open FiveGLean.TS38214.Csi (ceilLog2_mono)

/-! ## Frequency hopping -/

/-- `N_UL_hop`: the number of MSBs that select the hopping offset, from the number of offsets in
`frequencyHoppingOffsetListsDCI-0-2`. -/
@[req "REQ-38212-7.3.1.1.3-020"]
def hopOffsetBits (offsets : Nat) : Nat := if offsets ≤ 2 then 1 else 2

/-- With at least two resource block groups the type 1 field has room for the offset bits. -/
theorem hop_bits_fit (n offsets : Nat) (h : 2 ≤ n) : hopOffsetBits offsets ≤ fdraBits n := by
  have h3 : 3 ≤ n * (n + 1) / 2 := by
    have : 2 * 3 ≤ n * (n + 1) := Nat.mul_le_mul h (by omega)
    omega
  have h2 : 2 ≤ fdraBits n := by
    have := ceilLog2_mono h3
    exact this
  unfold hopOffsetBits
  split <;> omega

/-! ## SRS resource indicators -/

/-- Number of SRS resource combinations of 1 to `min lmax n` layers out of `n` resources. -/
def sriValues (lmax n : Nat) : Nat := ((List.range (min lmax n)).map fun k => n.choose (k + 1)).sum

/-- Width of the SRS resource indicator: the resource combinations for non-codebook based
transmission, the resources for codebook based transmission. -/
@[req "REQ-38212-7.3.1.1.3-071" "REQ-38212-7.3.1.1.3-079" "REQ-38212-7.3.1.1.3-080"]
def sriBits (nonCodebook : Bool) (lmax n : Nat) : Nat :=
  if nonCodebook then clog (sriValues lmax n) else clog n

/-- Width of the second SRS resource indicator of non-codebook based transmission, whose number
of layers is already given by the first one. -/
@[req "REQ-38212-7.3.1.1.3-086"]
def sri2Bits (lmax n : Nat) : Nat :=
  clog (((List.range (min lmax n)).map fun k => n.choose (k + 1)).foldl max 0)

theorem foldl_max_le_sum (l : List Nat) (a : Nat) : l.foldl max a ≤ a + l.sum := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    have := ih (max a x)
    simp only [List.foldl_cons, List.sum_cons]
    omega

/-- The second indicator is never wider than the first. -/
theorem sri2Bits_le (lmax n : Nat) : sri2Bits lmax n ≤ sriBits true lmax n := by
  have := foldl_max_le_sum ((List.range (min lmax n)).map fun k => n.choose (k + 1)) 0
  simp only [Nat.zero_add] at this
  exact ceilLog2_mono this

/-! ## Downlink assignment indices -/

/-- The HARQ-ACK codebook of the multicast service. -/
inductive Multicast
  | none | fdmSemiStatic | dynamic
  deriving Repr, DecidableEq

/-- Widths of the first, second and third downlink assignment index. -/
@[req "REQ-38212-7.3.1.1.3-049" "REQ-38212-7.3.1.1.3-050" "REQ-38212-7.3.1.1.3-052"
  "REQ-38212-7.3.1.1.3-056"]
def daiWidths (configured dynamic twoSubCodebooks : Bool) (mc : Multicast) : List Nat :=
  if !configured then [0, 0, 0]
  else [if dynamic then 2 else 1, if dynamic && twoSubCodebooks then 2 else 0,
    match mc with | .none => 0 | .fdmSemiStatic => 1 | .dynamic => 2]

/-- A configured downlink assignment index takes one to six bits in total. -/
@[req "REQ-38212-7.3.1.1.3-045" "REQ-38212-7.3.1.1.3-047"]
theorem daiWidths_sum (configured dynamic two : Bool) (mc : Multicast) :
    (daiWidths configured dynamic two mc).sum = 0 ↔ configured = false := by
  revert configured dynamic two
  cases mc <;> decide

theorem daiWidths_sum_le (configured dynamic two : Bool) (mc : Multicast) :
    (daiWidths configured dynamic two mc).sum ≤ 6 := by
  revert configured dynamic two
  cases mc <;> decide

/-! ## Other fields -/

/-- The beta offset indicator for `offsets` configured offset indexes (`0` when the beta offsets
are semi-static). -/
@[req "REQ-38212-7.3.1.1.3-205"]
def betaOffsetBits (offsets : Nat) : Nat :=
  if offsets = 0 then 0 else if offsets = 2 then 1 else 2

/-- The open-loop power control parameter set indication. -/
@[req "REQ-38212-7.3.1.1.3-220" "REQ-38212-7.3.1.1.3-222" "REQ-38212-7.3.1.1.3-223"]
def olpcBits (configured sriPresent : Bool) (param : Fin 2) : Nat :=
  if !configured then 0 else if sriPresent then 1 else param.val + 1

/-- The DMRS sequence initialization bit exists only without transform precoding. -/
@[req "REQ-38212-7.3.1.1.3-207" "REQ-38212-7.3.1.1.3-208" "REQ-38212-7.3.1.1.3-209"]
def dmrsInitBits (configured transformPrecoding : Bool) : Nat :=
  flag (configured && !transformPrecoding)

/-- A grant without shared channel data must trigger a CSI report, or an SRS if the UE supports
triggering SRS only. -/
@[req "REQ-38212-7.3.1.1.3-212" "REQ-38212-7.3.1.1.3-213" "REQ-38212-7.3.1.1.3-214"]
def validGrant (ulSch srsOnlySupported : Bool) (csiRequest srsRequest : Nat) : Bool :=
  ulSch || csiRequest != 0 || (srsOnlySupported && srsRequest != 0)

theorem validGrant_monotone (ulSch : Bool) (csiRequest srsRequest : Nat)
    (h : validGrant ulSch false csiRequest srsRequest = true) :
    validGrant ulSch true csiRequest srsRequest = true := by
  simp only [validGrant, Bool.false_and, Bool.or_false, Bool.true_and, Bool.or_eq_true] at h ⊢
  exact Or.inl h

/-! ## The fields -/

/-- The configuration that the size of format 0_2 depends on. -/
structure Cfg where
  carrierBits : Fin 4
  sulIndicator : Bool
  nBwpRrc : Nat
  alloc : Allocation
  nRB : Nat
  start : Nat
  granularity : Nat
  nRBG : Nat
  nTimeDomain : Nat
  hopping : Bool
  rvBits : Fin 3
  transformIndicator : Bool
  harqBits : Fin 6
  daiConfigured : Bool
  daiDynamic : Bool
  twoSubCodebooks : Bool
  daiMulticast : Multicast
  secondTpc : Bool
  twoSrsSets : Bool
  sriBits : Nat
  sri2Bits : Nat
  precodingBits : Nat
  precoding2Bits : Nat
  antennaPortBits : Nat
  srsParam : Fin 3
  sul : Bool
  srsOffsets : Nat
  csiRequestBits : Fin 7
  ptrsBits : Nat
  ptrs2Bits : Nat
  betaOffsets : Nat
  dmrsInit : Bool
  transformPrecoding : Bool
  nAccess : Nat
  olpcConfigured : Bool
  sriPresent : Bool
  olpcParam : Fin 2
  priority : Bool
  invalidSymbols : Bool
  skippingDurations : Nat
  searchSpaceGroups : Nat
  mgCancellation : Bool

/-- Identifier, carrier, supplementary uplink, bandwidth part, frequency, time and hopping. -/
@[req "REQ-38212-7.3.1.1.3-003" "REQ-38212-7.3.1.1.3-005" "REQ-38212-7.3.1.1.3-007"
  "REQ-38212-7.3.1.1.3-014"]
def Cfg.head (c : Cfg) : List Nat :=
  [1, c.carrierBits.val, flag c.sulIndicator, bwpBits c.nBwpRrc,
   freqBits c.alloc c.nRB c.start c.granularity c.nRBG, clog c.nTimeDomain,
   if c.alloc ≠ .type0 ∧ c.hopping = true then 1 else 0]

/-- MCS, NDI, RV, transform precoder, HARQ process, assignment indices and power commands. -/
@[req "REQ-38212-7.3.1.1.3-031" "REQ-38212-7.3.1.1.3-037" "REQ-38212-7.3.1.1.3-060"
  "REQ-38212-7.3.1.1.3-061"]
def Cfg.harq (c : Cfg) : List Nat :=
  [5, 1, c.rvBits.val, flag c.transformIndicator, c.harqBits.val] ++
    daiWidths c.daiConfigured c.daiDynamic c.twoSubCodebooks c.daiMulticast ++
    [2, if c.secondTpc then 2 else 0]

/-- SRS resource set and resource indicators, precoding and antenna ports. -/
@[req "REQ-38212-7.3.1.1.3-062" "REQ-38212-7.3.1.1.3-101" "REQ-38212-7.3.1.1.3-130"
  "REQ-38212-7.3.1.1.3-150"]
def Cfg.mimo (c : Cfg) : List Nat :=
  [if c.twoSrsSets then 2 else 0, c.sriBits, c.sri2Bits, c.precodingBits, c.precoding2Bits,
   c.antennaPortBits]

/-- SRS request to the measurement gap cancellation. -/
@[req "REQ-38212-7.3.1.1.3-179" "REQ-38212-7.3.1.1.3-182" "REQ-38212-7.3.1.1.3-211"
  "REQ-38212-7.3.1.1.3-224"]
def Cfg.tail (c : Cfg) : List Nat :=
  [srsRequestBits c.srsParam c.sul, clog c.srsOffsets, c.csiRequestBits.val, c.ptrsBits,
   c.ptrs2Bits, betaOffsetBits c.betaOffsets, dmrsInitBits c.dmrsInit c.transformPrecoding, 1,
   clog c.nAccess, olpcBits c.olpcConfigured c.sriPresent c.olpcParam, flag c.priority,
   flag c.invalidSymbols, adaptationBits c.skippingDurations c.searchSpaceGroups,
   flag c.mgCancellation]

/-- The number of information bits of format 0_2, before any zero padding. -/
def Cfg.size (c : Cfg) : Nat := c.head.sum + c.harq.sum + c.mimo.sum + c.tail.sum

/-- Identifier, MCS, new data indicator, power command and UL-SCH indicator are always there. -/
theorem size_ge (c : Cfg) : 10 ≤ c.size := by
  simp only [Cfg.size, Cfg.head, Cfg.harq, Cfg.tail, List.sum_append, List.sum_cons,
    List.sum_nil]
  omega

/-! ## Precoding widths stated for format 0_2 -/

/-- Table 7.3.1.1.2-2 as named by format 0_2: 4, 5, 6 bits. -/
@[req "REQ-38212-7.3.1.1.3-104"]
theorem widths_2 : hasWidths pmi2 [4, 5, 6] = true := Dci01.widths_2

@[req "REQ-38212-7.3.1.1.3-105"]
theorem widths_2A : hasWidths pmi2A [4, 5] = true := Dci01.widths_2A

@[req "REQ-38212-7.3.1.1.3-106"]
theorem widths_2B : hasWidths pmi2B [4, 6] = true := Dci01.widths_2B

@[req "REQ-38212-7.3.1.1.3-134"]
theorem widths_2C : hasWidths pmi2C [3, 4, 5] = true := Dci01.widths_2C

@[req "REQ-38212-7.3.1.1.3-135"]
theorem widths_2D : hasWidths pmi2D [3, 4] = true := Dci01.widths_2D

@[req "REQ-38212-7.3.1.1.3-136"]
theorem widths_2E : hasWidths pmi2E [3, 4] = true := Dci01.widths_2E

@[req "REQ-38212-7.3.1.1.3-107" "REQ-38212-7.3.1.1.3-137"]
theorem widths_3 : hasWidths pmi3 [2, 4, 5] = true := Dci01.widths_3

@[req "REQ-38212-7.3.1.1.3-108" "REQ-38212-7.3.1.1.3-138"]
theorem widths_3A : hasWidths pmi3A [3, 4] = true := Dci01.widths_3A

@[req "REQ-38212-7.3.1.1.3-109"]
theorem widths_4 : hasWidths pmi4 [2, 4] = true := Dci01.widths_4

@[req "REQ-38212-7.3.1.1.3-110"]
theorem widths_4A : hasWidths pmi4A [2] = true := Dci01.widths_4A

@[req "REQ-38212-7.3.1.1.3-139"]
theorem widths_4B : hasWidths pmi4B [1, 3] = true := Dci01.widths_4B

@[req "REQ-38212-7.3.1.1.3-140"]
theorem widths_4C : hasWidths pmi4C [2] = true := Dci01.widths_4C

@[req "REQ-38212-7.3.1.1.3-111" "REQ-38212-7.3.1.1.3-141"]
theorem widths_5 : hasWidths pmi5 [1, 3] = true := Dci01.widths_5

@[req "REQ-38212-7.3.1.1.3-112" "REQ-38212-7.3.1.1.3-142"]
theorem widths_5A : hasWidths pmi5A [2] = true := Dci01.widths_5A

@[req "REQ-38212-7.3.1.1.3-113"]
theorem widths_5D : hasWidths pmi5D [7] = true := Dci01.widths_5D

@[req "REQ-38212-7.3.1.1.3-114"]
theorem widths_5E : hasWidths pmi5E [4, 6, 7] = true := Dci01.widths_5E

@[req "REQ-38212-7.3.1.1.3-115"]
theorem widths_5G : hasWidths pmi5G [6, 7, 8] = true := Dci01.widths_5G

@[req "REQ-38212-7.3.1.1.3-116"]
theorem widths_5H : hasWidths pmi5H [3] = true := Dci01.widths_5H

@[req "REQ-38212-7.3.1.1.3-117"]
theorem widths_5J : hasWidths pmi5J [5, 9, 10] = true := Dci01.widths_5J

/-- Table 7.3.1.1.2-5L: stated 4, 7, 9 or 10 bits here too, but one column needs 11
(F38212-3). -/
@[req "REQ-38212-7.3.1.1.3-118"]
theorem widths_5L : columnWidths pmi5L = [4, 7, 9, 11] := Dci01.widths_5L

@[req "REQ-38212-7.3.1.1.3-119"]
theorem widths_5M : hasWidths pmi5M [6, 7, 8] = true := Dci01.widths_5M

@[req "REQ-38212-7.3.1.1.3-120"]
theorem widths_5N : hasWidths pmi5N [4] = true := Dci01.widths_5N

@[req "REQ-38212-7.3.1.1.3-121"]
theorem widths_5O : hasWidths pmi5O [6, 9, 10] = true := Dci01.widths_5O

@[req "REQ-38212-7.3.1.1.3-122"]
theorem widths_5P : hasWidths pmi5P [5, 7, 9, 10] = true := Dci01.widths_5P

@[req "REQ-38212-7.3.1.1.3-123"]
theorem widths_5T : hasWidths pmi5T [3] = true := Dci01.widths_5T

@[req "REQ-38212-7.3.1.1.3-124" "REQ-38212-7.3.1.1.3-144"]
theorem widths_5U : hasWidths pmi5U [2] = true := Dci01.widths_5U

@[req "REQ-38212-7.3.1.1.3-143"]
theorem widths_5V : hasWidths pmi5V [2] = true := Dci01.widths_5V

end FiveGLean.TS38212.Dci02
