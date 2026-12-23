/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38214.McsSelect

/-!
# TS 38.214 clause 5.1.2.1: PDSCH repetition and time domain restrictions

Redundancy versions over transmission occasions (Tables 5.1.2.1-2 and 5.1.2.1-3), the mapping of
two TCI states onto occasions, the reference symbol of the start symbol, mapping type
restrictions and the minimum scheduling offset.
-/

namespace FiveGLean.TS38214.PdschRepetition

/-! ### Redundancy versions -/

/-- The position of `rv_id` in the cycle `0, 2, 3, 1`. -/
def rvPosition : Fin 4 → Nat
  | 0 => 0
  | 2 => 1
  | 3 => 2
  | 1 => 3

def rvCycle (i : Nat) : Fin 4 :=
  match i % 4 with
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | _ => 1

/-- Table 5.1.2.1-2: the redundancy version of the `n`-th occasion, for the `rv_id` in the
DCI. -/
@[req "REQ-38214-5.1.2.1-042"]
def rvOf (rvid : Fin 4) (n : Nat) : Fin 4 := rvCycle (rvPosition rvid + n)

/-- A PDSCH without a corresponding PDCCH transmission (semi-persistent) has no `rv_id` in a
DCI: it is assumed to be 0. -/
@[req "REQ-38214-5.1.2.1-039" "REQ-38214-5.1.2.1-045" "REQ-38214-5.1.2.1-050"]
def rvOfTransmission (dciRvid : Option (Fin 4)) (n : Nat) : Fin 4 := rvOf (dciRvid.getD 0) n

/-- The first occasion uses the signalled version. -/
theorem rvOf_zero (r : Fin 4) : rvOf r 0 = r := by
  revert r
  decide

theorem rvOf_period (r : Fin 4) (n : Nat) : rvOf r (n + 4) = rvOf r n := by
  unfold rvOf rvCycle
  rw [show (rvPosition r + (n + 4)) % 4 = (rvPosition r + n) % 4 by omega]

/-- Four consecutive occasions carry all four versions. -/
theorem rvOf_all : ∀ r : Fin 4, [rvOf r 0, rvOf r 1, rvOf r 2, rvOf r 3].Nodup := by
  decide

/-- Table 5.1.2.1-3: the second TCI state adds `sequenceOffsetforRV`. -/
@[req "REQ-38214-5.1.2.1-092"]
def rvSecond (rvid : Fin 4) (rvs : Nat) (n : Nat) : Fin 4 :=
  ⟨((rvOf rvid n).val + rvs) % 4, Nat.mod_lt _ (by decide)⟩

theorem rvSecond_zero_offset (r : Fin 4) (n : Nat) : rvSecond r 0 n = rvOf r n := by
  apply Fin.ext
  have := (rvOf r n).isLt
  simp only [rvSecond, Nat.add_zero]
  omega

/-! ### Two TCI states over the occasions -/

inductive TciMapping where
  | cyclic | sequential
  deriving DecidableEq, Repr

/-- Which of the two states (0 or 1) applies to occasion `i`, with more than two occasions:
`1 2 1 2 …` for `cyclicMapping`, `1 1 2 2 1 1 …` for `sequenticalMapping`. -/
@[req "REQ-38214-5.1.2.1-087" "REQ-38214-5.1.2.1-088" "REQ-38214-5.1.2.1-089"]
def tciOfOccasion (m : TciMapping) (i : Nat) : Fin 2 :=
  match m with
  | .cyclic => ⟨i % 2, Nat.mod_lt _ (by decide)⟩
  | .sequential => ⟨i / 2 % 2, Nat.mod_lt _ (by decide)⟩

/-- With two occasions the second state is applied to the second one. -/
def tciOfTwo (i : Fin 2) : Fin 2 := i

theorem cyclic_two_eq (i : Fin 2) : tciOfOccasion .cyclic i.val = tciOfTwo i := by
  revert i
  decide

/-- The number of occasions before `i` that use the same state: the index `n` of the redundancy
version tables, counted per state. -/
@[req "REQ-38214-5.1.2.1-091"]
def indexWithinState (m : TciMapping) (i : Nat) : Nat :=
  (List.range i).countP fun j => tciOfOccasion m j == tciOfOccasion m i

theorem indexWithinState_le (m : TciMapping) (i : Nat) : indexWithinState m i ≤ i := by
  have := List.countP_le_length (p := fun j => tciOfOccasion m j == tciOfOccasion m i)
    (l := List.range i)
  simpa [indexWithinState] using this

/-! ### Configurations that exclude each other -/

/-- `pdsch-AggregationFactor` goes neither with `repetitionNumber` nor with a repetition scheme,
and rows with several SLIVs do not repeat. -/
@[req "REQ-38214-5.1.2.1-053" "REQ-38214-5.1.2.1-054"]
def aggregationApplies (configured : Option Nat) (repetitionNumber scheme multiSliv : Bool) :
    Option Nat :=
  if repetitionNumber || scheme || multiSliv then none else configured

/-- With semi-persistent scheduling the repetitions fit in one period. -/
@[req "REQ-38214-5.1.2.1-038"]
def spsRepetitionFits (spsFactor configFactor : Option Nat) (slotDuration period : Nat) : Bool :=
  match spsFactor <|> configFactor with
  | some k => decide (k * slotDuration ≤ period)
  | none => true

/-- With repetition (aggregation) the PDSCH has one layer; each occasion of a two-TCI repetition
has at most two. -/
@[req "REQ-38214-5.1.2.1-080" "REQ-38214-5.1.2.1-090"]
def layersValid (aggregated : Bool) (layers : Nat) : Bool :=
  decide (1 ≤ layers ∧ layers ≤ if aggregated then 1 else 2)

/-- Msg4 repetition needs the capability, the flag in the MCS field and an MCS index below 29. -/
@[req "REQ-38214-5.1.2.1-040"]
def msg4Repeats (configured capability msbMcs : Bool) (mcs : Nat) : Bool :=
  configured && capability && msbMcs && decide (mcs < 29)

/-! ### Start symbol and mapping type -/

/-- The reference symbol `S0` of `S`: the start of the PDCCH monitoring occasion for DCI 1_2 with
`referenceOfSLIVDCI-1-2`, `K0 = 0` and mapping type B; otherwise the start of the slot. -/
@[req "REQ-38214-5.1.2.1-007" "REQ-38214-5.1.2.1-009"]
def referenceSymbol (referenceConfigured dci12 typeB : Bool) (k0 occasionStart : Nat) : Nat :=
  if referenceConfigured && dci12 && typeB && k0 == 0 then occasionStart else 0

/-- Mapping type A in the slot of its PDCCH needs the PDCCH within the first three symbols. -/
@[req "REQ-38214-5.1.2.1-065" "REQ-38214-5.1.2.1-066"]
def typeAAllowed (sameSlot : Bool) (pdcchLastSymbols : List Nat) : Bool :=
  !sameSlot || pdcchLastSymbols.all fun s => decide (s < 3)

/-- Mapping type B does not start before its PDCCH. -/
@[req "REQ-38214-5.1.2.1-067"]
def typeBAllowed (pdcchFirstSymbol pdschFirstSymbol : Nat) : Bool :=
  decide (pdcchFirstSymbol ≤ pdschFirstSymbol)

/-! ### Minimum scheduling offset -/

/-- The smallest `K0` allowed under the restriction: `⌈K0min · 2^μ' / 2^μ⌉`, where `μ'` is the
numerology of the new active BWP on a BWP change and `μ` otherwise. -/
def minK0 (k0min mu muNew : Nat) : Nat := (k0min * 2 ^ muNew + 2 ^ mu - 1) / 2 ^ mu

/-- Without a BWP change the bound is `K0min` itself. -/
theorem minK0_same (k mu : Nat) : minK0 k mu mu = k := by
  unfold minK0
  have h : 0 < 2 ^ mu := Nat.two_pow_pos mu
  rw [show k * 2 ^ mu + 2 ^ mu - 1 = (2 ^ mu - 1) + k * 2 ^ mu by omega,
    Nat.add_mul_div_right _ _ h, Nat.div_eq_of_lt (by omega)]
  omega

/-- The minimum scheduling offset restriction concerns a PDSCH scheduled with C-RNTI, CS-RNTI or
MCS-C-RNTI: a `K0` below the scaled restriction is then not expected, except in the common search
space of CORESET 0 with a default table and in the recovery search space. It does not apply with
SI-RNTI, MSGB-RNTI or RA-RNTI. -/
@[req "REQ-38214-5.1.2.1-072" "REQ-38214-5.1.2.1-071"]
def k0Allowed (k0min : Option Nat) (mu muNew : Nat) (rnti : PdschRnti)
    (css0DefaultTable recoverySearchSpace : Bool) (k0 : Nat) : Bool :=
  !(rnti == .cRnti || rnti == .csRnti || rnti == .mcsCRnti) ||
    css0DefaultTable || recoverySearchSpace || k0min.all fun m => decide (minK0 m mu muNew ≤ k0)

/-! ### Tests -/

example : rvOf 2 1 = 3 := by decide
example : rvSecond 0 2 1 = 0 := by decide
example : tciOfOccasion .sequential 5 = 0 := by decide
example : indexWithinState .sequential 5 = 3 := by decide
example : minK0 3 1 0 = 2 := by decide
example : k0Allowed (some 3) 1 0 .cRnti false false 1 = false := by decide
example : k0Allowed (some 3) 1 0 .cRnti false false 2 = true := by decide
example : k0Allowed (some 3) 1 0 .siRnti false false 0 = true := by decide
example : rvOfTransmission none 1 = 2 := by decide

end FiveGLean.TS38214.PdschRepetition
