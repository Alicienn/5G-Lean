/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import Mathlib.Data.List.Nodup
import FiveGLean.TS38213.RandomAccess
import FiveGLean.TS38213.SlotFormat

/-!
# TS 38.213 clauses 8 and 8.1: PRACH occasions

First and second PRACH occasions, validity of occasions, the mapping of SS/PBCH block indexes
to occasions, the PRACH mask, preamble repetition sets, and the timing of a PDCCH ordered
PRACH. Symbols and slots are counted from the start of the period considered.
-/

namespace FiveGLean.TS38213.Prach

open SlotFormat (Sym)

/-! ### First and second PRACH occasions (clause 8) -/

inductive Kind | first | second
  deriving DecidableEq, Repr

/-- In paired spectrum or on a supplementary uplink, and without a common TDD
configuration, every PRACH occasion is a first occasion. -/
@[req "REQ-38213-8-006" "REQ-38213-8-004"]
def allFirst (pairedOrSul hasTdd : Bool) : Bool := pairedOrSul || !hasTdd

/-- Kind of a PRACH occasion in unpaired spectrum with a common TDD configuration.
`ulOrFlex`: only uplink or flexible symbols; `onlySbfd`: only SBFD symbols; `sbfdDl`: at
least one SBFD symbol is downlink in the common configuration; `single`, `dual`: the SBFD
RACH configuration provided. `none`: neither. -/
@[req "REQ-38213-8-008" "REQ-38213-8-009"]
def occasionKind (ulOrFlex onlySbfd sbfdDl single dual : Bool) : Option Kind :=
  if ulOrFlex && !dual then some .first
  else if dual || (onlySbfd && sbfdDl && single) then some .second
  else none

/-- Only Type-1 random access uses second PRACH occasions. -/
@[req "REQ-38213-8-011"]
def typeAllowed (kind : Kind) (type2 : Bool) : Bool := kind == .first || !type2

/-- The clause 8.1 procedures run separately on the two kinds of occasions. -/
@[req "REQ-38213-8-010"]
def byKind (occasions : List (Kind × Nat)) (k : Kind) : List Nat :=
  (occasions.filter (·.1 == k)).map (·.2)

/-! ### Validity of PRACH occasions (clause 8.1) -/

/-- `N_gap` of Table 8.1-2 for preamble SCS 480 and 960 kHz. -/
@[req "REQ-38213-8.1-113" "REQ-38213-8.1-114"]
def nGapHigh (scsKhz : Nat) : Option Nat :=
  if scsKhz = 480 then some 8 else if scsKhz = 960 then some 16 else none

/-- `N_gap` of a preamble: 0 for format B4. -/
@[req "REQ-38213-8.1-106"]
def gapOf (formatB4 : Bool) (scsKhz : Nat) : Option Nat :=
  if formatB4 then some 0 else (RandomAccess.nGap scsKhz).or (nGapHigh scsKhz)

/-- What a slot holds around an occasion. `lastDl` and `lastSsb` are the symbol after the
last downlink or SS/PBCH symbol before the occasion (0 if none); `precedesSsb`: the
occasion comes before an SS/PBCH block of its slot; `onlyUl`: the occasion is within uplink
symbols. -/
structure Occasion where
  start : Nat
  onlyUl : Bool
  precedesSsb : Bool
  lastDlEnd : Nat
  lastSsbEnd : Nat
  deriving DecidableEq, Repr

/-- A first occasion with a common TDD configuration is valid if it is within uplink
symbols, or does not precede an SS/PBCH block and starts at least `gap` symbols after the
last downlink and SS/PBCH symbols. -/
@[req "REQ-38213-8.1-092"]
def validFirst (gap : Nat) (o : Occasion) : Bool :=
  o.onlyUl || (!o.precedesSsb && decide (o.lastDlEnd + gap ≤ o.start) &&
    decide (o.lastSsbEnd + gap ≤ o.start))

/-- The same for a candidate cell configured by `LTM-Config` with its TDD configuration;
without it, only the SS/PBCH blocks constrain the occasion. -/
@[req "REQ-38213-8.1-088" "REQ-38213-8.1-101" "REQ-38213-8.1-102" "REQ-38213-8.1-103"]
def validCandidate (hasTdd : Bool) (gap : Nat) (o : Occasion) : Bool :=
  if hasTdd then validFirst gap o
  else !o.precedesSsb && decide (o.lastSsbEnd + gap ≤ o.start)

/-- A second occasion: inside the active UL BWP and UL sub-band RBs, `gap` symbols after the
last non-SBFD downlink and SS/PBCH symbols, not overlapping an SS/PBCH symbol, and of the
symbol types of the provided SBFD RACH configuration. -/
@[req "REQ-38213-8.1-096" "REQ-38213-8.1-097" "REQ-38213-8.1-098" "REQ-38213-8.1-099"]
def validSecond (gap : Nat) (inSubband overlapsSsb : Bool) (o : Occasion) (onlySbfd sbfdDl single
    dual acrossTypes startsSbfd endsNonSbfd : Bool) : Bool :=
  inSubband && !overlapsSsb && decide (o.lastDlEnd + gap ≤ o.start) &&
    decide (o.lastSsbEnd + gap ≤ o.start) &&
    ((onlySbfd && sbfdDl && single) || (onlySbfd && dual) ||
      (dual && acrossTypes && startsSbfd && endsNonSbfd))

/-- A valid first occasion that is not uplink only never precedes an SS/PBCH block. -/
theorem validFirst_no_ssb (g : Nat) (o : Occasion) (h : validFirst g o = true)
    (hu : o.onlyUl = false) : o.precedesSsb = false ∧ o.lastSsbEnd + g ≤ o.start := by
  simp [validFirst, hu] at h
  exact ⟨h.1.1, h.2⟩

/-- With an adapted SS/PBCH periodicity, PRACH is not sent on a valid occasion that precedes
a block or starts less than `gap` symbols after the last one. The text says "and";
see AMB-3821303. -/
def transmitAfterAdaptation (gap : Nat) (o : Occasion) : Bool :=
  !o.precedesSsb && decide (o.lastSsbEnd + gap ≤ o.start)

/-- An occasion of `rach-ConfigAdapt` that overlaps one of the common configuration (not
adapted) in time and frequency is not valid. -/
@[req "REQ-38213-8.1-008"]
def adaptedValid (overlapsCommon : Bool) : Bool := !overlapsCommon

/-! ### Mapping of SS/PBCH block indexes to valid occasions -/

/-- Type-2 with a common configuration of occasions: `Q` preambles of the index `n` start at
`n N_total / N + R`. -/
@[req "REQ-38213-8.1-033"]
def msgAStart (nSsbPerRo nTotal r n : Nat) : Nat :=
  RandomAccess.preambleStart nSsbPerRo nTotal n + r

/-- Preambles are mapped in groups, one group per SS/PBCH block index of an occasion, in the
order of clause 8.1 (preamble index first). `ssbPerOcc = N` when `N ≥ 1`, else 1;
`occPerSsb = 1/N` when `N < 1`, else 1. Only the groups of complete mapping cycles of the
`total` occasions of the association period are mapped; a cycle may start inside an occasion
(AMB-3861). -/
def mappedGroups (ssbPerOcc occPerSsb nSsb total : Nat) : Nat :=
  total / occPerSsb * ssbPerOcc / nSsb * nSsb

/-- The SS/PBCH block indexes of occasion `k` (in mapping order): its group `j` carries the
position `k / occPerSsb * ssbPerOcc + j` of the cyclic list, when that group belongs to a
complete cycle. -/
@[req "REQ-38213-8.1-037" "REQ-38213-8.1-038"]
def ssbsOfOccasion (ssbPerOcc occPerSsb total : Nat) (ssbs : List Nat) (k : Nat) : List Nat :=
  (List.range ssbPerOcc).filterMap fun j =>
    if k / occPerSsb * ssbPerOcc + j < mappedGroups ssbPerOcc occPerSsb ssbs.length total then
      ssbs[(k / occPerSsb * ssbPerOcc + j) % ssbs.length]?
    else none

/-- Occasions of an association period that are used: those holding a group of a complete
mapping cycle; the rest carry no index and are not used. -/
@[req "REQ-38213-8.1-046"]
def usedOccasions (ssbPerOcc occPerSsb nSsb total : Nat) : Nat :=
  (mappedGroups ssbPerOcc occPerSsb nSsb total + ssbPerOcc - 1) / ssbPerOcc * occPerSsb

theorem usedOccasions_le (p q n t : Nat) (hp : 0 < p) : usedOccasions p q n t ≤ t := by
  unfold usedOccasions mappedGroups
  have h1 : t / q * p / n * n ≤ t / q * p := Nat.div_mul_le_self _ _
  have h2 : (t / q * p / n * n + p - 1) / p ≤ t / q := by
    rw [Nat.div_le_iff_le_mul_add_pred hp, Nat.mul_comm p]
    omega
  exact Nat.le_trans (Nat.mul_le_mul_right _ h2) (Nat.div_mul_le_self _ _)

private theorem countP_cycles (len i c : Nat) (hi : i < len) :
    (List.range (c * len)).countP (fun g => g % len == i) = c := by
  induction c with
  | zero => simp
  | succ c ih =>
    have h1 : (List.range len).countP ((fun g => g % len == i) ∘ (c * len + ·)) =
        (List.range len).countP (· == i) := by
      refine List.countP_congr fun x hx => ?_
      have hx' := List.mem_range.1 hx
      simp [Function.comp, Nat.mod_eq_of_lt hx']
    have h2 : (List.range len).countP (· == i) = 1 :=
      List.count_eq_one_of_mem List.nodup_range (List.mem_range.2 hi)
    rw [Nat.succ_mul, List.range_add, List.countP_append, List.countP_map, ih, h1, h2]

/-- **Every SS/PBCH block index gets the same number of preamble groups** in an association
period, namely the number of complete mapping cycles. -/
theorem mapped_count (p q len total i : Nat) (hi : i < len) :
    (List.range (mappedGroups p q len total)).countP (fun g => g % len == i) =
      total / q * p / len :=
  countP_cycles len i _ hi

/-- So every index is mapped at least once exactly when the period holds as many groups as there
are indexes, the condition that selects the association period. -/
theorem mapped_at_least_once_iff (p q len total i : Nat) (hi : i < len) :
    0 < (List.range (mappedGroups p q len total)).countP (fun g => g % len == i) ↔
      len ≤ total / q * p := by
  rw [mapped_count p q len total i hi, Nat.div_pos_iff]
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

/-- Occasions are ordered by frequency index, then time index in the slot, then slot; the
indexes are mapped in that order (preamble order within an occasion comes first). -/
@[req "REQ-38213-8.1-042" "REQ-38213-8.1-043" "REQ-38213-8.1-044"]
def occasionOrder (nFreq nTime freq time slot : Nat) : Nat := (slot * nTime + time) * nFreq + freq

/-- The frequency index varies first, then the time index. -/
@[req "REQ-38213-8.1-074" "REQ-38213-8.1-075"]
theorem occasionOrder_lex (nF nT f t s : Nat) :
    (∀ f', f < f' → occasionOrder nF nT f t s < occasionOrder nF nT f' t s) ∧
      (∀ f' t', f < nF → t < t' → occasionOrder nF nT f t s < occasionOrder nF nT f' t' s) := by
  refine ⟨fun f' h => Nat.add_lt_add_left h _, fun f' t' hf ht => ?_⟩
  have h1 : (s * nT + t + 1) * nF ≤ (s * nT + t') * nF := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1
  unfold occasionOrder
  omega

theorem occasionOrder_inj (nF nT f t s f' t' s' : Nat) (hf : f < nF) (hf' : f' < nF)
    (ht : t < nT) (ht' : t' < nT) (h : occasionOrder nF nT f t s = occasionOrder nF nT f' t' s') :
    f = f' ∧ t = t' ∧ s = s' := by
  unfold occasionOrder at h
  have hF : 0 < nF := by omega
  have hT : 0 < nT := by omega
  have h1 := congrArg (· % nF) h
  have h2 := congrArg (· / nF) h
  simp only [Nat.mul_comm _ nF, Nat.mul_add_mod, Nat.mod_eq_of_lt hf, Nat.mod_eq_of_lt hf'] at h1
  simp only [Nat.mul_comm _ nF, Nat.mul_add_div hF, Nat.div_eq_of_lt hf,
    Nat.div_eq_of_lt hf', Nat.add_zero] at h2
  have h3 := congrArg (· % nT) h2
  have h4 := congrArg (· / nT) h2
  simp only [Nat.mul_comm _ nT, Nat.mul_add_mod, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt ht'] at h3
  simp only [Nat.mul_comm _ nT, Nat.mul_add_div hT, Nat.div_eq_of_lt ht,
    Nat.div_eq_of_lt ht', Nat.add_zero] at h4
  exact ⟨h1, h3, h4⟩

/-- The association pattern period is a whole number of association periods such that the
mapping repeats at most every 160 ms. -/
@[req "REQ-38213-8.1-047"]
def patternPeriodOk (periodMs count : Nat) : Bool := decide (0 < count) && decide (count * periodMs ≤ 160)

/-- Adapted occasions of the mask of Table 8.1-0: the first half, quarter, eighth or
sixteenth of the association periods of `K_mask` pattern periods. -/
@[req "REQ-38213-8.1-013" "REQ-38213-8.1-014" "REQ-38213-8.1-015" "REQ-38213-8.1-016"]
def maskedPeriod (maskIndex total period : Nat) : Bool := decide (period < total / 2 ^ (maskIndex + 1))

/-- A larger mask index selects a subset. -/
theorem maskedPeriod_antitone (m total p : Nat) (h : maskedPeriod (m + 1) total p = true) :
    maskedPeriod m total p = true := by
  simp only [maskedPeriod, decide_eq_true_eq] at h ⊢
  have h2 : total / 2 ^ (m + 1 + 1) ≤ total / 2 ^ (m + 1) := by
    rw [Nat.pow_succ 2 (m + 1), ← Nat.div_div_eq_div_mul]
    exact Nat.div_le_self _ _
  omega

/-- The PRACH mask index selects the occasion among those of the SS/PBCH block index, in the
first available mapping cycle, the numbering restarting in each cycle. -/
@[req "REQ-38213-8.1-062" "REQ-38213-8.1-063"]
def selectOccasion (maskIndex : Nat) (cycles : List (List Nat)) : Option Nat :=
  (cycles.filterMap (·[maskIndex]?)).head?

theorem selectOccasion_first (m : Nat) (c : List Nat) (rest : List (List Nat)) (o : Nat)
    (h : c[m]? = some o) : selectOccasion m (c :: rest) = some o := by
  simp [selectOccasion, h]

/-! ### Preamble repetition sets -/

/-- Start positions, among the valid occasions of one frequency and SS/PBCH block index in
time order, of the sets of `nRep` consecutive occasions: after a set, the next one starts
`offset` occasions later (`msg1-RepetitionTimeOffsetROGroup`), or after the set. -/
@[req "REQ-38213-8.1-072" "REQ-38213-8.1-079" "REQ-38213-8.1-080" "REQ-38213-8.1-077"]
def setStarts (nRep total : Nat) (offset : Option Nat) : List Nat :=
  let step := max nRep (offset.getD nRep)
  (List.range (if step = 0 then 0 else (total + step - nRep) / step)).map (· * step)

/-- Every set lies within the occasions of the period. -/
theorem setStarts_fit (nRep total : Nat) (off : Option Nat) :
    ∀ s ∈ setStarts nRep total off, s + nRep ≤ total := by
  intro s hs
  simp only [setStarts, List.mem_map, List.mem_range] at hs
  obtain ⟨i, hi, rfl⟩ := hs
  split at hi
  · omega
  case isFalse hstep =>
    have hpos : 0 < max nRep (off.getD nRep) := Nat.pos_of_ne_zero hstep
    have h1 := (Nat.le_div_iff_mul_le hpos).1 (Nat.succ_le_of_lt hi)
    have h2 : nRep ≤ max nRep (off.getD nRep) := Nat.le_max_left _ _
    rw [Nat.succ_mul] at h1
    omega

/-- Sets do not share occasions. -/
theorem setStarts_apart (nRep total : Nat) (off : Option Nat) :
    (setStarts nRep total off).Pairwise fun a b => a + nRep ≤ b := by
  unfold setStarts
  rw [List.pairwise_map]
  refine List.Pairwise.imp ?_ List.pairwise_lt_range
  intro a b hab
  have h1 : nRep ≤ max nRep (off.getD nRep) := Nat.le_max_left _ _
  have h2 := Nat.mul_le_mul_right (max nRep (off.getD nRep)) (Nat.succ_le_of_lt hab)
  rw [Nat.succ_mul] at h2
  omega

/-- The repetition time period: the smallest number of association pattern periods that
holds, for every SS/PBCH block index, at least one set (`setsAfter n` is the smallest
number of sets per index after `n` pattern periods). -/
@[req "REQ-38213-8.1-069"]
def repetitionPeriod (setsAfter : Nat → Nat) (bound : Nat) : Option Nat :=
  (List.range bound).find? fun n => 0 < setsAfter n

theorem repetitionPeriod_has (f : Nat → Nat) (b n : Nat) (h : repetitionPeriod f b = some n) :
    0 < f n := by
  have := List.find?_some h
  simpa using this

/-! ### PDCCH ordered PRACH and single cell restrictions -/

/-- With `cellSpecificKoffset` the occasion comes after slot `n + 2^mu K_offset`. -/
@[req "REQ-38213-8.1-057"]
def ntnOccasionOk (n mu kOffset slot : Nat) : Bool := n + 2 ^ mu * kOffset < slot

/-- Two linked PDCCH candidates: the order ends with the later one. -/
@[req "REQ-38213-8.1-058" "REQ-38213-8.1-059" "REQ-38213-6-047"]
def orderEnd (last1 : Nat) (last2 : Option Nat) : Nat := max last1 (last2.getD 0)

/-- Time in microseconds that separates the end of the PDCCH order from the PRACH:
`N_T2 + Δ_BWPSwitching + Δ_Delay + T_switch + T_SSB + Δ_RF/BB`, where `Δ_Delay` is 0.5 ms
in FR1 and 0.25 ms in FR2. -/
@[req "REQ-38213-8.1-115" "REQ-38213-8.1-118"]
def orderGapUs (nT2 bwpSwitch tSwitch tSsb rfBb : Nat) (fr1 : Bool) : Nat :=
  nT2 + bwpSwitch + (if fr1 then 500 else 250) + tSwitch + tSsb + rfBb

/-- `T_SSB` and `Δ_RF/BB` are zero for a serving cell. -/
@[req "REQ-38213-8.1-120" "REQ-38213-8.1-121"]
def candidateOnly (servingCell : Bool) (value : Nat) : Nat := if servingCell then 0 else value

/-- For preambles of 1.25 or 5 kHz, `N_2` assumes `mu = 0`; otherwise the smaller of the
SCS of the order and of the PRACH. -/
@[req "REQ-38213-8.1-116" "REQ-38213-8.1-122"]
def n2Mu (longFormat : Bool) (orderMu prachMu : Nat) : Nat :=
  if longFormat then 0 else min orderMu prachMu

/-- Required separation in symbols between PRACH and PUSCH, PUCCH or SRS in different
slots, by the smallest SCS configuration. -/
@[req "REQ-38213-8.1-127"]
def separationSymbols (mu : Nat) : Option Nat :=
  if mu ≤ 1 then some 2 else if mu ≤ 3 then some 4 else if mu = 5 then some 16
  else if mu = 6 then some 32 else none

/-- PRACH and another uplink transmission: not in the same slot, and at least `N` symbols
apart in different slots. -/
@[req "REQ-38213-8.1-124" "REQ-38213-8.1-125"]
def prachAndUl (sameSlot : Bool) (gapSymbols n : Nat) : Bool := !sameSlot && decide (n ≤ gapSymbols)

/-- A UE with `SSB-MTC-AdditionalPCI` does not send PRACH and receive the SS/PBCH block of
another cell in one slot. -/
@[req "REQ-38213-8.1-129"]
def pciSlotOk (prach ssbOtherCell : Bool) : Bool := !(prach && ssbOtherCell)

end FiveGLean.TS38213.Prach
