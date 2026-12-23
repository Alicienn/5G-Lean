/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38212.FallbackDci
import FiveGLean.TS38214.Sidelink.Alloc
import Mathlib.Tactic.Ring

/-!
# TS 38.212 clauses 7.3.1.4, 8.3 and 8.4: sidelink control information

Field widths of the SCI formats 1-A, 1-B, 2-A, 2-B, 2-C and 2-D and of the DCI formats 3_0 and
3_2, and the size alignment of the DCI formats 3_x. Theorems:

* the frequency and time resource values of TS 38.214 clause 8.1.5 fit the fields of format 1-A;
* for a given `sl-NumReservedBits` the size of format 1-A does not depend on inter-UE
  coordination or on the transmission structure (`sci1a_tail`);
* a request in format 2-C can always be padded to the size of an information report;
* after alignment all monitored DCI formats 3_x have the same size.
-/

namespace FiveGLean.TS38212.Sidelink

open FiveGLean.TS38212.Fallback (clog)
open FiveGLean.TS38214.Csi (le_two_pow_ceilLog2)
open FiveGLean.TS38214.Sidelink (trivEncode triv_lt frivEncode2 frivEncode3 frivWidth2 frivWidth3
  blockSum)

/-! ## Resource assignment fields -/

/-- `sl-MaxNumPerReserve`. -/
inductive MaxNum
  | two | three
  deriving Repr, DecidableEq

/-- Width of a frequency resource assignment over `n` sub-channels (or RB sets). -/
@[req "REQ-38212-8.3.1.1-007" "REQ-38212-8.3.1.1-010" "REQ-38212-8.3.1.1-011"]
def freqBits (m : MaxNum) (n : Nat) : Nat :=
  match m with
  | .two => clog (n * (n + 1) / 2)
  | .three => clog (n * (n + 1) * (2 * n + 1) / 6)

/-- With `interlaceRB`: the width of the RB set allocation plus that of the sub-channel
allocation. -/
def interlaceFreqBits (m : MaxNum) (nRbSet nSubch : Nat) : Nat :=
  freqBits m nRbSet + freqBits m nSubch

/-- The `X + Y` bits of the frequency resource assignment with `interlaceRB`: the RB set
allocation (`X` MSBs), then the sub-channel allocation (`Y` LSBs). -/
@[req "REQ-38212-8.3.1.1-009"]
def interlaceFreqField (rbSetAlloc subchAlloc : List Bool) : List Bool :=
  rbSetAlloc ++ subchAlloc

theorem length_interlaceFreqField (m : MaxNum) (nRbSet nSubch : Nat) (x y : List Bool)
    (hx : x.length = freqBits m nRbSet) (hy : y.length = freqBits m nSubch) :
    (interlaceFreqField x y).length = interlaceFreqBits m nRbSet nSubch := by
  simp [interlaceFreqField, interlaceFreqBits, hx, hy]

/-- Width of the time resource assignment. -/
@[req "REQ-38212-8.3.1.1-012" "REQ-38212-8.3.1.2-009"]
def timeBits : MaxNum → Nat
  | .two => 5
  | .three => 9

/-- Every time resource value of TS 38.214 fits the 9-bit field. -/
theorem triv_fits_three (l : List Nat) (v : Nat) (h : trivEncode l = some v) :
    v < 2 ^ timeBits .three := triv_lt l v h

/-- With two resources per reservation the value fits 5 bits. -/
theorem triv_fits_two (l : List Nat) (v : Nat) (hl : l.length ≤ 1) (h : trivEncode l = some v) :
    v < 2 ^ timeBits .two := by
  show v < 32
  match l, hl with
  | [], _ =>
    simp only [trivEncode, Option.some.injEq] at h
    omega
  | [t], _ =>
    simp only [trivEncode] at h
    split at h
    · simp only [Option.some.injEq] at h
      omega
    · contradiction

theorem two_mul_blockSum2 (n : Nat) : ∀ k, k ≤ n →
    2 * blockSum (frivWidth2 n) (n + 1 - k) k = k * (k + 1) := by
  intro k
  induction k with
  | zero => simp [blockSum]
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    have e : n + 1 - (k + 1) + 1 = n + 1 - k := by omega
    have w : frivWidth2 n (n + 1 - (k + 1)) = k + 1 := by unfold frivWidth2; omega
    rw [blockSum, e, w, Nat.mul_add, ih']
    ring

theorem six_mul_blockSum3 (n : Nat) : ∀ k, k ≤ n →
    6 * blockSum (frivWidth3 n) (n + 1 - k) k = k * (k + 1) * (2 * k + 1) := by
  intro k
  induction k with
  | zero => simp [blockSum]
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    have e : n + 1 - (k + 1) + 1 = n + 1 - k := by omega
    have w : frivWidth3 n (n + 1 - (k + 1)) = (k + 1) * (k + 1) := by
      unfold frivWidth3
      have : n + 1 - (n + 1 - (k + 1)) = k + 1 := by omega
      rw [this]
    rw [blockSum, e, w, Nat.mul_add, ih']
    ring

theorem blockSum_split (w : Nat → Nat) (s a b : Nat) :
    blockSum w s (a + b) = blockSum w s a + blockSum w (s + a) b := by
  induction a generalizing s with
  | zero => simp [blockSum]
  | succ a ih =>
    have e2 : s + 1 + a = s + (1 + a) := by omega
    have e3 : s + (a + 1) = s + (1 + a) := by omega
    simp only [Nat.succ_add, blockSum]
    rw [ih, e2, e3, Nat.add_assoc]

/-- A value inside block `l` is below the sum of all `n` blocks. -/
theorem lt_blockSum_total (w : Nat → Nat) (n l r : Nat) (hl : 1 ≤ l) (hln : l ≤ n)
    (hr : r < w l) : blockSum w 1 (l - 1) + r < blockSum w 1 n := by
  have hn : n = (l - 1) + (1 + (n - l)) := by omega
  have e1 : 1 + (l - 1) = l := by omega
  have h1 : blockSum w l (1 + (n - l)) = w l + blockSum w (l + 1) (n - l) := by
    rw [Nat.add_comm 1, blockSum]
  have hs := blockSum_split w 1 (l - 1) (1 + (n - l))
  rw [← hn, e1, h1] at hs
  omega

/-- Every two-resource `FRIV` of TS 38.214 fits the frequency field of format 1-A. -/
theorem friv2_fits (n l n1 : Nat) (hl : 1 ≤ l) (hln : l ≤ n) (h1 : n1 < n + 1 - l) :
    frivEncode2 n l n1 < 2 ^ freqBits .two n := by
  have hlt := lt_blockSum_total (frivWidth2 n) n l n1 hl hln h1
  have hs := two_mul_blockSum2 n n (Nat.le_refl n)
  have e : n + 1 - n = 1 := by omega
  rw [e] at hs
  have htot : blockSum (frivWidth2 n) 1 n = n * (n + 1) / 2 := by omega
  rw [htot] at hlt
  exact Nat.lt_of_lt_of_le hlt (le_two_pow_ceilLog2 (n * (n + 1) / 2))

/-- Every three-resource `FRIV` fits as well. -/
theorem friv3_fits (n l n1 n2 : Nat) (hl : 1 ≤ l) (hln : l ≤ n) (h1 : n1 < n + 1 - l)
    (h2 : n2 < n + 1 - l) : frivEncode3 n l n1 n2 < 2 ^ freqBits .three n := by
  have hr : n1 + n2 * (n + 1 - l) < frivWidth3 n l := by
    unfold frivWidth3
    have : (n2 + 1) * (n + 1 - l) ≤ (n + 1 - l) * (n + 1 - l) := Nat.mul_le_mul_right _ h2
    rw [Nat.succ_mul] at this
    omega
  have hlt := lt_blockSum_total (frivWidth3 n) n l _ hl hln hr
  have hs := six_mul_blockSum3 n n (Nat.le_refl n)
  have e : n + 1 - n = 1 := by omega
  rw [e] at hs
  have htot : blockSum (frivWidth3 n) 1 n = n * (n + 1) * (2 * n + 1) / 6 := by omega
  rw [htot] at hlt
  exact Nat.lt_of_lt_of_le hlt (le_two_pow_ceilLog2 (n * (n + 1) * (2 * n + 1) / 6))

/-! ## SCI format 1-A -/

/-- The configuration that the size of SCI format 1-A depends on. -/
structure Sci1aConfig where
  maxNum : MaxNum
  nSubch : Nat
  /-- `N_RBset` when `sl-TransmissionStructureForPSCCHandPSSCH` is `interlaceRB`. -/
  interlaceRbSets : Option Nat
  /-- `sl-TransmissionStructureForPSCCHandPSSCH` is configured (either value). -/
  structureConfigured : Bool
  /-- Entries of `sl-ResourceReservePeriodList` with `sl-MultiReserveResource`, else `0`. -/
  nPeriods : Nat
  nDmrsPatterns : Nat
  /-- Number of `sl-Additional-MCS-Table` tables (0, 1 or 2). -/
  extraMcsTables : Nat
  /-- `sl-PSFCH-Period` is 2 or 4. -/
  psfchPeriod24 : Bool
  nReserved : Nat
  /-- `sl-IndicationUE-B` is `enabled`. -/
  iucEnabled : Bool

/-- Number of reserved bits of format 1-A. -/
def Sci1aConfig.reservedBits (c : Sci1aConfig) : Nat :=
  if !c.iucEnabled && !c.structureConfigured then c.nReserved
  else if c.iucEnabled && c.structureConfigured then c.nReserved - 2
  else c.nReserved - 1

/-- The reserved bits of format 1-A, which are set to zero. -/
@[req "REQ-38212-8.3.1.1-022" "REQ-38212-8.3.1.1-023" "REQ-38212-8.3.1.1-024"]
def Sci1aConfig.reservedField (c : Sci1aConfig) : List Bool :=
  List.replicate c.reservedBits false

@[req "REQ-38212-8.3.1.1-025" "REQ-38212-8.3.1.1-026" "REQ-38212-8.3.1.1-027"]
def Sci1aConfig.cotBits (c : Sci1aConfig) : Nat := if c.structureConfigured then 1 else 0

@[req "REQ-38212-8.3.1.1-028" "REQ-38212-8.3.1.1-030"]
def Sci1aConfig.conflictBits (c : Sci1aConfig) : Nat := if c.iucEnabled then 1 else 0

/-- The conflict information receiver flag: with `sl-IndicationUE-B` enabled, whether the UE
can be a UE to receive conflict information (bit value `1`) or cannot (bit value `0`); the
field is absent otherwise. -/
@[req "REQ-38212-8.3.1.1-029"]
def Sci1aConfig.conflictReceiver (c : Sci1aConfig) (field : List Bool) : Option Bool :=
  if c.iucEnabled then field.head? else none

/-- The reserved bits, the COT sharing flag and the conflict information receiver flag always
take `sl-NumReservedBits` bits together. -/
theorem sci1a_tail (c : Sci1aConfig) (h : 2 ≤ c.nReserved) :
    c.reservedBits + c.cotBits + c.conflictBits = c.nReserved := by
  unfold Sci1aConfig.reservedBits Sci1aConfig.cotBits Sci1aConfig.conflictBits
  cases c.iucEnabled <;> cases c.structureConfigured <;> simp <;> omega

/-- The field widths of SCI format 1-A, in order. -/
@[req "REQ-38212-8.3.1.1-003" "REQ-38212-8.3.1.1-015" "REQ-38212-8.3.1.1-016"
  "REQ-38212-8.3.1.1-018"]
def Sci1aConfig.widths (c : Sci1aConfig) : List Nat :=
  [3,
   match c.interlaceRbSets with
   | some r => interlaceFreqBits c.maxNum r c.nSubch
   | none => freqBits c.maxNum c.nSubch,
   timeBits c.maxNum, clog c.nPeriods, clog c.nDmrsPatterns,
   2, 2, 1, 5, min c.extraMcsTables 2, if c.psfchPeriod24 then 1 else 0,
   c.reservedBits, c.cotBits, c.conflictBits]

def Sci1aConfig.size (c : Sci1aConfig) : Nat := c.widths.sum

/-- UEs with and without inter-UE coordination decode format 1-A with the same size. -/
theorem sci1a_size_iuc (c : Sci1aConfig) (h : 2 ≤ c.nReserved) (b : Bool) :
    Sci1aConfig.size { c with iucEnabled := b } = c.size := by
  have h1 : Sci1aConfig.reservedBits { c with iucEnabled := b } + c.cotBits +
      Sci1aConfig.conflictBits { c with iucEnabled := b } = c.nReserved :=
    sci1a_tail { c with iucEnabled := b } h
  have h2 := sci1a_tail c h
  have hc : Sci1aConfig.cotBits { c with iucEnabled := b } = c.cotBits := rfl
  simp only [Sci1aConfig.size, Sci1aConfig.widths, List.sum_cons, List.sum_nil, hc]
  omega

/-! ## SCI format 1-B -/

/-- Width of the resource ID indication: one further SL PRS resource with two resources per
reservation, two with three. -/
def resourceIdBits (m : MaxNum) (n : Nat) : Nat :=
  match m with
  | .two => clog n
  | .three => clog (n * n)

/-- Two resource IDs below `n` can be encoded together in the `⌈2 log₂ n⌉`-bit field. -/
theorem resourceId_pair_fits (n a b : Nat) (ha : a < n) (hb : b < n) :
    a * n + b < 2 ^ resourceIdBits .three n := by
  have h : (a + 1) * n ≤ n * n := Nat.mul_le_mul_right _ ha
  rw [Nat.succ_mul] at h
  exact Nat.lt_of_lt_of_le (by omega : a * n + b < n * n) (le_two_pow_ceilLog2 (n * n))

/-- The field widths of SCI format 1-B. -/
@[req "REQ-38212-8.3.1.2-005" "REQ-38212-8.3.1.2-006" "REQ-38212-8.3.1.2-007"
  "REQ-38212-8.3.1.2-012"]
def sci1bWidths (m : MaxNum) (longSourceId request : Bool) (nPeriods nPrs nReserved : Nat) :
    List Nat :=
  [3, if longSourceId then 24 else 12, 24, 2, clog nPeriods, timeBits m, resourceIdBits m nPrs,
   if request then 1 else 0, nReserved]

/-! ## Second-stage SCI formats -/

/-- The 2nd-stage SCI format field of format 1-A; `none` is reserved. -/
@[req "REQ-38212-8.3.1.1-034" "REQ-38212-8.3.1.1-036" "REQ-38212-8.3.1.1-038"
  "REQ-38212-8.3.1.1-040"]
def secondStage (code : Nat) (structureConfigured cotFlag : Bool) : Option String :=
  match code with
  | 0 => some "2-A"
  | 1 => if structureConfigured then none else some "2-B"
  | 2 => if structureConfigured && cotFlag then none else some "2-C"
  | 3 => if structureConfigured then none else some "2-D"
  | _ => none

/-- Fields common to formats 2-A and 2-C: HARQ process, NDI, RV, source and destination IDs,
HARQ feedback indicator. -/
def commonBits : Nat := 4 + 1 + 2 + 8 + 16 + 1

/-- Bits of the remaining COT duration and of one slot location part: `⌈log₂(10 · 2^μ)⌉`. -/
def slotBits (mu : Nat) : Nat := clog (10 * 2 ^ mu)

/-- Size of format 2-A; `cot`: the COT sharing flag of format 1-A is set. -/
@[req "REQ-38212-8.4.1.1-009" "REQ-38212-8.4.1.1-010" "REQ-38212-8.4.1.1-012"
  "REQ-38212-8.4.1.1-015"]
def sci2aSize (cot : Bool) (mu : Nat) : Nat :=
  commonBits + 2 + 1 + if cot then 2 + 2 + 24 + slotBits mu else 0

/-- Size of format 2-B: zone ID and communication range requirement. -/
@[req "REQ-38212-8.4.1.2-009" "REQ-38212-8.4.1.2-010"]
def sci2bSize : Nat := commonBits + 12 + 4

/-- Size of format 2-C providing coordination information.
`rbSets` is `some N_RBset` when `sl-TransmissionStructureForPSCCHandPSSCH` is `interlaceRB`. -/
@[req "REQ-38212-8.4.1.3-015" "REQ-38212-8.4.1.3-017" "REQ-38212-8.4.1.3-022"
  "REQ-38212-8.4.1.3-026"]
def sci2cProvideSize (nSubch : Nat) (rbSets : Option Nat) (nPeriods mu : Nat) : Nat :=
  commonBits + 1 + 1 +
    2 * (freqBits .three nSubch + (rbSets.map (freqBits .three)).getD 0 + 9 + clog nPeriods) +
    8 + (10 + slotBits mu) + 1 + 2 * clog nSubch + (rbSets.map fun r => 2 * clog r).getD 0

/-- Size of format 2-C requesting coordination information, before padding. -/
@[req "REQ-38212-8.4.1.3-028" "REQ-38212-8.4.1.3-031"]
def sci2cRequestSize (nSubch : Nat) (rbSets : Option Nat) (nPeriods mu : Nat) (typeByUeB : Bool) :
    Nat :=
  commonBits + 1 + 1 + 3 + clog nSubch + (rbSets.map clog).getD 0 + clog nPeriods +
    2 * (10 + slotBits mu) + if typeByUeB then 1 else 0

/-- Which resource set a request for coordination information asks for. -/
inductive ResourceSetKind
  | preferred | nonPreferred
  deriving Repr, DecidableEq

/-- The resource set type field of a request: one bit (`0` preferred, `1` non-preferred) if
`sl-DetermineResourceType` is `ueb`, no bit otherwise. -/
@[req "REQ-38212-8.4.1.3-034"]
def requestedResourceSet (typeByUeB : Bool) (field : List Bool) : Option ResourceSetKind :=
  if typeByUeB then field.head?.map fun b => if b then .nonPreferred else .preferred else none

/-- A request is never longer than an information report, so it can be padded to its size
(numerologies `μ ≤ 3`). -/
theorem sci2c_request_le_provide (nSubch : Nat) (rbSets : Option Nat) (nPeriods mu : Nat)
    (b : Bool) (hmu : mu ≤ 3) :
    sci2cRequestSize nSubch rbSets nPeriods mu b ≤ sci2cProvideSize nSubch rbSets nPeriods mu := by
  have hs : slotBits mu ≤ 7 := by
    have h : ∀ m ∈ [0, 1, 2, 3], slotBits m ≤ 7 := by decide +kernel
    exact h mu (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  unfold sci2cRequestSize sci2cProvideSize
  cases rbSets <;> cases b <;> simp <;> omega

/-- Format 2-D: the width of the embedded SCI format payload for format 2-A or 2-B, the larger of
the two payload sizes. -/
def embeddedBits (mu : Nat) (cot : Bool) : Nat := max (sci2aSize cot mu) sci2bSize

/-- The embedded SCI format payload field with format 2-A or 2-B: the fields of the embedded
format, followed by the padding bits that bring it to `embeddedBits`. The clause does not give
the value of a padding bit, hence `pad`. -/
@[req "REQ-38212-8.4.1.4-012" "REQ-38212-8.4.1.4-014"]
def embeddedPayload (mu : Nat) (cot pad : Bool) (fields : List Bool) : List Bool :=
  fields ++ List.replicate (embeddedBits mu cot - fields.length) pad

theorem length_embeddedPayload (mu : Nat) (cot pad : Bool) (fields : List Bool)
    (h : fields.length ≤ embeddedBits mu cot) :
    (embeddedPayload mu cot pad fields).length = embeddedBits mu cot := by
  simp [embeddedPayload]
  omega

/-- Without COT sharing the embedded payload of format 2-D has the size of format 2-B. -/
theorem embeddedBits_no_cot (mu : Nat) : embeddedBits mu false = sci2bSize := by
  simp [embeddedBits, sci2aSize, sci2bSize, commonBits]

/-- Size of format 2-D. -/
@[req "REQ-38212-8.4.1.4-004" "REQ-38212-8.4.1.4-005"]
def sci2dSize (nPrs mu : Nat) (request cot : Bool) : Nat :=
  clog nPrs + (if request then 1 else 0) + 2 + embeddedBits mu cot

/-! ## DCI formats 3_x -/

/-- The fields of DCI format 3_0 before padding, for one transmit resource pool. -/
@[req "REQ-38212-7.3.1.4.1-003" "REQ-38212-7.3.1.4.1-004" "REQ-38212-7.3.1.4.1-013"
  "REQ-38212-7.3.1.4.1-016"]
def dci30Widths (m : MaxNum) (nPools nSubch : Nat) (rbSets : Option Nat) (nPsfchTimings : Nat)
    (configuredGrantRnti : Bool) : List Nat :=
  [clog nPools, 3, 4, 1, clog nSubch, (rbSets.map clog).getD 0,
   match rbSets with
   | some r => interlaceFreqBits m r nSubch
   | none => freqBits m nSubch,
   timeBits m, clog nPsfchTimings, 3, if configuredGrantRnti then 3 else 0, 2]

/-- The activation/release indication of DCI format 3_2: no bit unless the UE monitors the format
with `SL-PRS-CS-RNTI` (`configuredGrantRnti`), else `0` for release and `1` for activation;
`some true` means activation. -/
@[req "REQ-38212-7.3.1.4.3-011"]
def activation32 (configuredGrantRnti : Bool) (field : List Bool) : Option Bool :=
  if configuredGrantRnti then field.head? else none

/-- The fields of DCI format 3_2 before padding. -/
@[req "REQ-38212-7.3.1.4.3-003" "REQ-38212-7.3.1.4.3-004" "REQ-38212-7.3.1.4.3-009"]
def dci32Widths (m : MaxNum) (nPools nPrs : Nat) (configuredGrantRnti : Bool) : List Nat :=
  [clog nPools, 3, clog nPrs, timeBits m, resourceIdBits m nPrs,
   if configuredGrantRnti then 3 else 0, if configuredGrantRnti then 1 else 0]

/-- Sizes of the monitored DCI formats 3_0, 3_1 and 3_2 (`0`: not monitored). -/
structure Sizes3x where
  f30 : Nat
  f31 : Nat
  f32 : Nat
  deriving Repr, DecidableEq

/-- Each monitored format is padded to the larger size of the two others. -/
def align3x (s : Sizes3x) : Sizes3x :=
  let pad := fun own a b => if own = 0 then 0 else max own (max a b)
  ⟨pad s.f30 s.f31 s.f32, pad s.f31 s.f30 s.f32, pad s.f32 s.f30 s.f31⟩

/-- After alignment every monitored format 3_x has the size of the longest one. -/
theorem align3x_same_size (s : Sizes3x) :
    ∀ n ∈ [(align3x s).f30, (align3x s).f31, (align3x s).f32], n ≠ 0 →
      n = max s.f30 (max s.f31 s.f32) := by
  intro n hn h0
  simp only [align3x, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with h | h | h <;> split at h <;> omega

/-- The payloads of formats 3_0, 3_1 and 3_2 (empty: not monitored) after alignment: zeros are
appended to each up to its size of `align3x`. -/
@[req "REQ-38212-7.3.1.4.1-021" "REQ-38212-7.3.1.4.2-011" "REQ-38212-7.3.1.4.3-015"]
def pad3x (p30 p31 p32 : List Bool) : List Bool × List Bool × List Bool :=
  let s := align3x ⟨p30.length, p31.length, p32.length⟩
  (p30 ++ List.replicate (s.f30 - p30.length) false,
    p31 ++ List.replicate (s.f31 - p31.length) false,
    p32 ++ List.replicate (s.f32 - p32.length) false)

/-- Size of a format 3_0 or 3_2 given the sizes of the configurations of all transmit resource
pools: that of the configuration with the most information bits. -/
def poolSize (perPool : List Nat) : Nat := perPool.foldl max 0

/-- With several transmit resource pools, zeros are appended to format 3_0 or 3_2 up to
`poolSize`. -/
@[req "REQ-38212-7.3.1.4.1-020" "REQ-38212-7.3.1.4.3-014"]
def padPools (perPool : List Nat) (payload : List Bool) : List Bool :=
  payload ++ List.replicate (poolSize perPool - payload.length) false

end FiveGLean.TS38212.Sidelink
