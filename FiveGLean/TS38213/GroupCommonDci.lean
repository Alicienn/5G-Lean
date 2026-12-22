/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import Batteries.Data.List.Lemmas
import FiveGLean.Core.Spec
import FiveGLean.TS38213.PowerControl

/-!
# TS 38.213 clauses 11.2, 11.2A, 11.3, 11.4: group common DCI formats 2_1, 2_4, 2_2, 2_3

* DCI format 2_1 (downlink pre-emption, clause 11.2): the field of a serving cell, the set of
  symbols (the last `T_INT · N_symb^slot · 2^(μ - μ_INT)` symbols before the PDCCH, without the
  uplink symbols of `tdd-UL-DL-ConfigurationCommon`), `timeFrequencySet` `set0` (14 symbol groups)
  and `set1` (7 symbol groups of two PRB halves), bit 1 = no transmission.
* DCI format 2_4 (uplink cancellation, clause 11.2A): the groups of symbols and of PRBs addressed
  by the bits of the field, the cancellation of a PUSCH (from the earliest symbol of a group with
  bit 1) and of an SRS (symbols of the groups with bit 1), timeline restrictions.
* DCI format 2_2 (TPC for PUCCH and PUSCH, clause 11.3) and DCI format 2_3 (TPC and SRS request
  for SRS, clause 11.4): position and layout of the fields.

The equations (symbol count, group sizes, `N_INT`) are absent from the converted text
(AMB-3823); they have been compared with the rendered locked document (`docs/FROM_MEMORY.md`).
-/

namespace FiveGLean.TS38213.GroupDci

/-- `len` bits of a DCI payload (MSB first) starting at bit position `pos`. -/
def fieldBits (payload : List Bool) (pos len : Nat) : List Bool := (payload.drop pos).take len

/-- The bit at index `i` of a list (zero outside). -/
def bitAt (l : List Bool) (i : Nat) : Bool := l.getD i false

/-- The group index containing element `s` for consecutive groups of the given sizes; `j` is the
index of the first group. -/
def locate : List Nat → Nat → Nat → Option Nat
  | [], _, _ => none
  | x :: xs, s, j => if s < x then some j else locate xs (s - x) (j + 1)

/-- Split `n` elements into `g` groups of consecutive elements: each of the first `n mod g` groups
has `⌈n / g⌉` elements and each of the others `⌊n / g⌋`. -/
def groupSizes (n g : Nat) : List Nat :=
  (List.range g).map fun j => n / g + (if j < n % g then 1 else 0)

/-- The split of DCI format 2_4 (clause 11.2A): the groups of `⌊n / g⌋` elements come first and
the last `n mod g` groups have `⌈n / g⌉` elements (the opposite order of DCI format 2_1). -/
def groupSizesCeilLast (n g : Nat) : List Nat := (groupSizes n g).reverse

/-! ### DCI format 2_1 (clause 11.2) -/

/-- The indication granularity `timeFrequencySet`. -/
@[req "REQ-38213-11.2-005"]
inductive TimeFreqSet
  | set0 | set1
  deriving Repr, DecidableEq

/-- The field of the serving cell: `positionInDCI` gives the first bit, the field has 14 bits. -/
@[req "REQ-38213-11.2-003"]
def preemptionField (payload : List Bool) (positionInDCI : Nat) : List Bool :=
  fieldBits payload positionInDCI 14

/-- The configured positions fit in `dci-PayloadSize`. -/
@[req "REQ-38213-11.2-004"]
def preemptionFieldFits (payloadSize positionInDCI : Nat) : Bool :=
  positionInDCI + 14 ≤ payloadSize

/-- Number of symbols before the PDCCH reception: `T_INT · N_symb^slot · 2^(μ - μ_INT)` where `T_INT`
is the monitoring periodicity in slots, `μ` the SCS configuration of the serving cell with the field
and `μ_INT` that of the DL BWP of the PDCCH. The UE does not expect a value that is not an integer
(then `none`). -/
@[req "REQ-38213-11.2-009" "REQ-38213-11.2-012"]
def preemptionSymbolsTotal (tInt nSymbSlot mu muInt : Nat) : Option Nat :=
  let num := tInt * nSymbSlot * 2 ^ mu
  if num % 2 ^ muInt == 0 then some (num / 2 ^ muInt) else none

/-- The set of symbols: the last `nTotal` symbols before the first symbol `pdcchFirst` of the PDCCH
reception, excluding the symbols indicated as uplink by `tdd-UL-DL-ConfigurationCommon`
(`isUl`). Their number is `N_INT`. -/
@[req "REQ-38213-11.2-009" "REQ-38213-11.2-010" "REQ-38213-11.2-011"]
def preemptionSymbols (pdcchFirst nTotal : Nat) (isUl : Nat → Bool) : List Nat :=
  ((List.range nTotal).map (· + (pdcchFirst - nTotal))).filter fun s => !isUl s

/-- `set0`: bit `g` (14 bits from the MSB) refers to the `g`-th of 14 groups of consecutive symbols
of the set; `set1`: pair `g` (7 pairs from the MSB) refers to the `g`-th of 7 groups, the first bit
to the first `⌈N_PRB/2⌉` PRBs and the second to the last `⌊N_PRB/2⌋` PRBs. Bit `1` means no
transmission to the UE, bit `0` transmission. `symIdx` is the index of the symbol in the set (0 to
`N_INT - 1`) and `prbIdx` the PRB index in the active DL BWP. -/
@[req "REQ-38213-11.2-015" "REQ-38213-11.2-016"]
def preemptedBit (set : TimeFreqSet) (field : List Bool) (nInt nPrb symIdx prbIdx : Nat) :
    Option Bool :=
  match set with
  | .set0 => (locate (groupSizes nInt 14) symIdx 0).map fun g => bitAt field g
  | .set1 =>
    (locate (groupSizes nInt 7) symIdx 0).map fun g =>
      if prbIdx < (nPrb + 1) / 2 then bitAt field (2 * g) else bitAt field (2 * g + 1)

/-- The UE may assume that no transmission to it is present in the indicated PRBs and symbols; the
indication is not applicable to SS/PBCH block receptions. -/
@[req "REQ-38213-11.2-006" "REQ-38213-11.2-007"]
def noTransmissionAssumed (isSsbReception : Bool) (bit : Option Bool) : Bool :=
  !isSsbReception && bit == some true

/-! ### DCI format 2_4 (clause 11.2A) -/

/-- The field of the serving cell for an uplink carrier (`positionInDCI`) or the supplementary
uplink carrier (`positionInDCI-forSUL`); `nCi` is `ci-PayloadSize`. -/
@[req "REQ-38213-11.2A-003" "REQ-38213-11.2A-004"]
def cancellationField (payload : List Bool) (positionInDCI positionSul : Nat) (sul : Bool)
    (nCi : Nat) : List Bool :=
  fieldBits payload (if sul then positionSul else positionInDCI) nCi

/-- Number of symbols of the field: `timeDurationforCI` symbols when the monitoring periodicity of the
search space set is one slot and there is more than one monitoring occasion in a slot, otherwise the
PDCCH monitoring periodicity, in both cases without the SS/PBCH block symbols and DL symbols
(`excluded`). -/
@[req "REQ-38213-11.2A-010" "REQ-38213-11.2A-011" "REQ-38213-11.2A-012"]
def cancellationSymbols (periodOneSlotManyOccasions : Bool) (timeDurationForCI periodicitySymbols
    excluded : Nat) : Nat :=
  (if periodOneSlotManyOccasions then timeDurationForCI else periodicitySymbols) - excluded

/-- The bit of the field for symbol `sym` (index within the `nSymb` symbols) and PRB `prb` (index
within the `nPrb` PRBs of `frequencyRegionforCI`): the `nCi` bits are `nPart` sets (one per group of
symbols, `nPart` from `timeGranularityforCI`), the last `nSymb mod nPart` groups having `⌈·⌉`
symbols; the `nCi / nPart` bits of a set map to groups of PRBs in the same way. -/
@[req "REQ-38213-11.2A-014" "REQ-38213-11.2A-016"]
def cancelBit (field : List Bool) (nPart nSymb nPrb sym prb : Nat) : Bool :=
  let bi := field.length / nPart
  match locate (groupSizesCeilLast nSymb nPart) sym 0,
      locate (groupSizesCeilLast nPrb bi) prb 0 with
  | some gs, some gp => bitAt field (gs * bi + gp)
  | _, _ => false

/-- A group of symbols is cancelled when one of its PRB groups that contains a PRB of the
transmission has bit `1`. -/
def symbolGroupCancels (field : List Bool) (nPart nSymb nPrb : Nat) (txPrbs : List Nat) (sym : Nat) :
    Bool :=
  txPrbs.any fun p => cancelBit field nPart nSymb nPrb sym p

/-- PUSCH (or repetition) cancellation: all symbols from the earliest symbol of the transmission
that is in a group of symbols with bit `1` (and a PRB of the transmission). If the UE is provided
`uplinkCancellationPriority` only a PUSCH with priority 0 is cancelled. -/
@[req "REQ-38213-11.2A-022" "REQ-38213-11.2A-023" "REQ-38213-11.2A-024" "REQ-38213-11.2A-027"]
def cancelledPuschSymbols (priorityProvided : Bool) (priority : Nat) (field : List Bool)
    (nPart nSymb nPrb : Nat) (txSyms txPrbs : List Nat) : List Nat :=
  if priorityProvided && priority != 0 then []
  else
    match (txSyms.filter (symbolGroupCancels field nPart nSymb nPrb txPrbs)).min? with
    | none => []
    | some s0 => txSyms.filter (s0 ≤ ·)

/-- SRS cancellation: only the symbols in groups of symbols with bit `1`. -/
@[req "REQ-38213-11.2A-022" "REQ-38213-11.2A-024" "REQ-38213-11.2A-025" "REQ-38213-11.2A-028"]
def cancelledSrsSymbols (field : List Bool) (nPart nSymb nPrb : Nat) (txSyms txPrbs : List Nat) :
    List Nat :=
  txSyms.filter (symbolGroupCancels field nPart nSymb nPrb txPrbs)

/-- The indication applies to a PUSCH or SRS scheduled by a DCI format only if the last symbol of
the PDCCH that provided that DCI format is earlier than the first symbol of the PDCCH of DCI format
2_4. -/
@[req "REQ-38213-11.2A-019"]
def cancellationApplicable (scheduledByDci : Bool) (schedPdcchLast ci24PdcchFirst : Nat) : Bool :=
  !scheduledByDci || schedPdcchLast < ci24PdcchFirst

/-- After a cancellation the UE does not expect a second DCI format scheduling a PUSCH or SRS over
the cancelled symbols when the last symbol of the PDCCH of the second DCI format is no earlier than
the first symbol of the PDCCH of DCI format 2_4. -/
@[req "REQ-38213-11.2A-029"]
def secondSchedulingUnexpected (overlapsCancelled : Bool) (secondPdcchLast ci24PdcchFirst : Nat) :
    Bool :=
  overlapsCancelled && ci24PdcchFirst ≤ secondPdcchLast

/-- The first symbol of the cancellation window: the first symbol after `tProc` symbols from the end
of the PDCCH reception that carried DCI format 2_4. -/
@[req "REQ-38213-11.2A-020"]
def firstCancellableSymbol (pdcchLast tProc : Nat) : Nat := pdcchLast + tProc + 1

/-! ### DCI format 2_2 (clause 11.3) -/

/-- A TPC block of DCI format 2_2: the 2-bit TPC command and, when two power control adjustment
states are configured (`twoLoops`), the appended closed loop index. -/
structure TpcBlock where
  cmd : Nat
  loop : Option Nat
  deriving Repr, DecidableEq

def bitsToNat (bs : List Bool) : Nat := bs.foldl (fun a b => 2 * a + if b then 1 else 0) 0

/-- Length of the block: 2 bits plus the closed loop index bit when configured. -/
def tpcBlockLen (twoLoops : Bool) : Nat := if twoLoops then 3 else 2

/-- The TPC block starting at the configured position (`tpc-IndexPCell`, `tpc-IndexPUCCH-Scell`, ...
for PUCCH; `tpc-Index`, `tpc-IndexSUL` for PUSCH). -/
@[req "REQ-38213-11.3-003" "REQ-38213-11.3-004" "REQ-38213-11.3-008"]
def tpcBlock (payload : List Bool) (startBit : Nat) (twoLoops : Bool) : Option TpcBlock :=
  if startBit + tpcBlockLen twoLoops ≤ payload.length then
    some { cmd := bitsToNat (fieldBits payload startBit 2)
           loop := if twoLoops then some (bitsToNat (fieldBits payload (startBit + 2) 1)) else none }
  else none

/-- The same layout for PUSCH, on an uplink carrier or the supplementary uplink carrier of the
serving cell. -/
@[req "REQ-38213-11.3-012" "REQ-38213-11.3-013" "REQ-38213-11.3-014" "REQ-38213-11.3-017"]
def tpcBlockPusch (payload : List Bool) (tpcIndex tpcIndexSul : Nat) (sul twoLoops : Bool) :
    Option TpcBlock :=
  tpcBlock payload (if sul then tpcIndexSul else tpcIndex) twoLoops

/-- `targetCell`, or the cell of the PDCCH reception when `targetCell` is not provided. -/
@[req "REQ-38213-11.3-015" "REQ-38213-11.3-016"]
def targetCellOf (targetCell : Option Nat) (pdcchCell : Nat) : Nat := targetCell.getD pdcchCell

/-- The accumulated TPC command value of a PUCCH or PUSCH block in dB (Tables 7.2.1-1, 7.1.1-1). -/
def tpcValueDb (absolute : Bool) (b : TpcBlock) : Option Int :=
  if absolute then FiveGLean.TS38213.tpcAbsolute b.cmd else FiveGLean.TS38213.tpcAccumulated b.cmd

/-! ### DCI format 2_3 (clause 11.4) -/

/-- Applicability of DCI format 2_3: uplink carriers without PUSCH/PUCCH configuration, or carriers
with separate SRS power control adjustment states. -/
@[req "REQ-38213-11.4-001"]
def dci23Applicable (noPuschPucchConfigured separateSrsAdjustmentState : Bool) : Bool :=
  noPuschPucchConfigured || separateSrsAdjustmentState

inductive Dci23Type
  | typeA | typeB
  deriving Repr, DecidableEq

/-- Length of a field of DCI format 2_3 for `n` serving cells (`typeA`: a set of cells; `typeB`: one
cell, `n = 1`): a 2-bit TPC command per cell, a 2-bit SRS request for the set or the cell when
`fieldTypeFormat2-3` is 1, and a 1-bit closed loop indicator per cell when two separate power
control adjustment states are enabled for SRS. -/
@[req "REQ-38213-11.4-007" "REQ-38213-11.4-008" "REQ-38213-11.4-009"]
def dci23FieldLen (t : Dci23Type) (nCells : Nat) (srsRequest closedLoop : Bool) : Nat :=
  let n := match t with | .typeA => nCells | .typeB => 1
  2 * n + (if srsRequest then 2 else 0) + (if closedLoop then n else 0)

/-- The first bit of the field of a serving cell: `startingBitOfFormat2-3` for the non-supplementary
uplink carrier, `startingBitOfFormat2-3SUL-v1530` for the supplementary uplink carrier. -/
@[req "REQ-38213-11.4-011" "REQ-38213-11.4-012"]
def dci23StartBit (sul : Bool) (startingBit startingBitSul : Nat) : Nat :=
  if sul then startingBitSul else startingBit

/-! ### Properties -/

theorem groupSizes_length (n g : Nat) : (groupSizes n g).length = g := by
  simp [groupSizes]

theorem groupSizes_sum_aux (q r : Nat) : ∀ g : Nat,
    ((List.range g).map fun j => q + (if j < r then 1 else 0)).sum = g * q + min g r := by
  intro g
  induction g with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    by_cases h : m < r
    · simp [h, Nat.succ_mul]; omega
    · simp [h, Nat.succ_mul]; omega

/-- The groups partition the elements: the sizes add up to `n`. -/
theorem groupSizes_sum (n g : Nat) (hg : 0 < g) : (groupSizes n g).sum = n := by
  unfold groupSizes
  rw [groupSizes_sum_aux]
  have h1 := Nat.div_add_mod n g
  have h2 := Nat.mod_lt n hg
  have h3 : min g (n % g) = n % g := by omega
  rw [h3]
  have : g * (n / g) = n - n % g := by omega
  omega

/-- The sizes of two groups differ by at most one. -/
theorem groupSizes_balanced (n g : Nat) (x : Nat) (hx : x ∈ groupSizes n g) :
    n / g ≤ x ∧ x ≤ n / g + 1 := by
  unfold groupSizes at hx
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨j, _, rfl⟩ := hx
  split <;> omega

theorem locate_lt (sizes : List Nat) (s j k : Nat) (h : locate sizes s j = some k) :
    j ≤ k ∧ k < j + sizes.length := by
  induction sizes generalizing s j with
  | nil => simp [locate] at h
  | cons x xs ih =>
    unfold locate at h
    split at h
    · simp at h; subst h; simp
    · obtain ⟨h1, h2⟩ := ih (s - x) (j + 1) h
      simp only [List.length_cons]; omega

theorem locate_isSome (sizes : List Nat) (s j : Nat) (h : s < sizes.sum) :
    (locate sizes s j).isSome = true := by
  induction sizes generalizing s j with
  | nil => simp at h
  | cons x xs ih =>
    unfold locate
    split
    · simp
    · rename_i hs
      apply ih
      simp only [List.sum_cons] at h
      omega

/-- Every symbol of the set belongs to a group (`set0`), so every symbol has a bit. -/
theorem preemptedBit_isSome_set0 (field : List Bool) (nInt nPrb s p : Nat) (h : s < nInt) :
    (preemptedBit .set0 field nInt nPrb s p).isSome = true := by
  unfold preemptedBit
  simp only [Option.isSome_map]
  apply locate_isSome
  rw [groupSizes_sum nInt 14 (by decide)]
  exact h

theorem preemptedBit_isSome_set1 (field : List Bool) (nInt nPrb s p : Nat) (h : s < nInt) :
    (preemptedBit .set1 field nInt nPrb s p).isSome = true := by
  unfold preemptedBit
  simp only [Option.isSome_map]
  apply locate_isSome
  rw [groupSizes_sum nInt 7 (by decide)]
  exact h

/-- An all-zero field never indicates a pre-emption. -/
theorem noTransmissionAssumed_zero (ssb : Bool) (field : List Bool) (hz : ∀ b ∈ field, b = false)
    (set : TimeFreqSet) (nInt nPrb s p : Nat) :
    noTransmissionAssumed ssb (preemptedBit set field nInt nPrb s p) = false := by
  have hb : ∀ i, bitAt field i = false := by
    intro i
    unfold bitAt
    rw [List.getD_eq_getElem?_getD]
    cases h : field[i]? with
    | none => rfl
    | some b => exact hz b (List.mem_of_getElem? h)
  unfold noTransmissionAssumed preemptedBit
  cases set <;> simp [hb]

/-- No symbol is both a symbol of the set and an uplink symbol. -/
theorem preemptionSymbols_not_ul (pdcchFirst nTotal : Nat) (isUl : Nat → Bool) (s : Nat)
    (h : s ∈ preemptionSymbols pdcchFirst nTotal isUl) : isUl s = false := by
  unfold preemptionSymbols at h
  simp only [List.mem_filter] at h
  simpa using h.2

/-- `N_INT` is at most the number of symbols before the PDCCH reception. -/
theorem preemptionSymbols_length_le (pdcchFirst nTotal : Nat) (isUl : Nat → Bool) :
    (preemptionSymbols pdcchFirst nTotal isUl).length ≤ nTotal := by
  unfold preemptionSymbols
  refine Nat.le_trans (List.length_filter_le _ _) ?_
  simp

/-- When `μ = μ_INT` the symbol count is an integer: `T_INT · N_symb^slot`. -/
theorem preemptionSymbolsTotal_same_scs (t n mu : Nat) :
    preemptionSymbolsTotal t n mu mu = some (t * n) := by
  unfold preemptionSymbolsTotal
  have h : 0 < 2 ^ mu := Nat.two_pow_pos mu
  simp only [Nat.mul_mod_left, beq_self_eq_true, ite_true]
  congr 1
  exact Nat.mul_div_cancel _ h

/-- A PUSCH cancellation only removes symbols of the transmission, and a suffix of it. -/
theorem cancelledPuschSymbols_sub (pp : Bool) (pr : Nat) (field : List Bool) (nPart nSymb nPrb : Nat)
    (tx txPrbs : List Nat) :
    ∀ s ∈ cancelledPuschSymbols pp pr field nPart nSymb nPrb tx txPrbs, s ∈ tx := by
  intro s hs
  unfold cancelledPuschSymbols at hs
  split at hs
  · simp at hs
  · split at hs
    · simp at hs
    · simp only [List.mem_filter] at hs
      exact hs.1

theorem cancelledSrsSymbols_sub (field : List Bool) (nPart nSymb nPrb : Nat) (tx txPrbs : List Nat) :
    ∀ s ∈ cancelledSrsSymbols field nPart nSymb nPrb tx txPrbs, s ∈ tx := by
  intro s hs
  unfold cancelledSrsSymbols at hs
  simp only [List.mem_filter] at hs
  exact hs.1

/-- A PUSCH with a priority other than 0 is not cancelled when `uplinkCancellationPriority` is
provided. -/
theorem cancelledPuschSymbols_priority (pr : Nat) (hpr : pr ≠ 0) (field : List Bool)
    (nPart nSymb nPrb : Nat) (tx txPrbs : List Nat) :
    cancelledPuschSymbols true pr field nPart nSymb nPrb tx txPrbs = [] := by
  simp [cancelledPuschSymbols, hpr]

/-- The block of DCI format 2_2 has the configured length. -/
theorem tpcBlock_loop (payload : List Bool) (start : Nat) (twoLoops : Bool) (b : TpcBlock)
    (h : tpcBlock payload start twoLoops = some b) : b.loop.isSome = twoLoops := by
  unfold tpcBlock at h
  split at h
  · simp at h; subst h; cases twoLoops <;> simp
  · simp at h

theorem bitsToNat_lt_four (payload : List Bool) (pos : Nat) : bitsToNat (fieldBits payload pos 2) < 4 := by
  unfold fieldBits bitsToNat
  generalize payload.drop pos = l
  match l with
  | [] => simp
  | [a] => cases a <;> simp
  | a :: b :: rest => cases a <;> cases b <;> simp

end FiveGLean.TS38213.GroupDci
