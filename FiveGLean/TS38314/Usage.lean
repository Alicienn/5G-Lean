/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38314.Basic

/-!
# TS 38.314 clauses 4.2.1.7 to 4.2.1.10: PRB usage, PDCP packets, split-DRB delay, CCE usage

* PRB usage for MIMO (clause 4.2.1.7): `M(T) = floor (sum_i sum_j M1_ij * L_ij /
  (sum_j P_j * Alpha) * 100)` and its variants with a statistical layer factor `beta`
  and with the enhanced spatial normalisation `LM(T)`.
* Number of PDCP packets in a split-DRB scenario (4.2.1.8) and total RAN delay (4.2.1.9).
* PDCCH CCE usage (4.2.1.10).

Fractional constants (`Alpha`, `beta`, `Lave`, in the range 1.00 to 100.00) are natural
numbers in hundredths. A sampling occasion is one symbol.
-/

namespace FiveGLean.TS38314

/-! ## PRB usage and CCE usage -/

/-- One sampling occasion `j` (one symbol): the PRBs (or CCEs) available on a single MIMO
layer `P_j`, the maximum number of scheduled layers `Lmax_j`, and for each scheduled UE
`i` the count `M1_ij` used on a single layer and the number of layers `L_ij`. -/
structure UsageOcc where
  /-- `P_j(T)`. -/
  avail : Nat
  /-- `Lmax_j(T)`, the maximum number of scheduling layers at this occasion. -/
  lmax : Nat := 0
  /-- `(M1_ij(T), L_ij(T))` for each scheduled UE. -/
  ues : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- `sum_i M1_ij * L_ij` of an occasion. -/
def UsageOcc.used (o : UsageOcc) : Nat := (o.ues.map fun p => p.1 * p.2).sum

/-- `sum_j sum_i M1_ij * L_ij`. -/
def totalUsed (os : List UsageOcc) : Nat := (os.map UsageOcc.used).sum

/-- `sum_j P_j`. -/
def totalAvail (os : List UsageOcc) : Nat := (os.map UsageOcc.avail).sum

/-- The constant `Alpha` is configured in the range 1.00 to 100.00 (hundredths). For MIMO
the PDCCH CCE usage parameter "should be set to 1.00-100.00". -/
@[req "REQ-38314-4.2.1.10.1-002"]
def AlphaOk (alpha100 : Nat) : Prop := 100 ≤ alpha100 ∧ alpha100 ≤ 10000

/-- Clauses 4.2.1.7.1, 4.2.1.7.2 and 4.2.1.10.1: `floor (used / (sum P * Alpha) * 100)` with
`Alpha` in hundredths: `used * 100 * 100 / (sum P * alpha100)`. Also the statistical-layer
variants 4.2.1.7.3 and 4.2.1.7.4, with `beta = max Lave` in place of `Alpha`. -/
-- see AMB-9421
def usagePct (scale100 : Nat) (os : List UsageOcc) : Option Nat :=
  if totalAvail os * scale100 = 0 then none
  else some (totalUsed os * 100 * 100 / (totalAvail os * scale100))

/-- "With this parameter, `M(T)` should not be larger than 100": when the constant is large
enough for the usage (the used count times 100 is at most the available count times the
constant in hundredths), the percentage is at most 100. -/
@[req "REQ-38314-4.2.1.7.1-001" "REQ-38314-4.2.1.7.2-001" "REQ-38314-4.2.1.10.1-004"]
theorem usagePct_le_100 (scale100 : Nat) (os : List UsageOcc)
    (h : totalUsed os * 100 ≤ totalAvail os * scale100) (m : Nat)
    (hm : usagePct scale100 os = some m) : m ≤ 100 := by
  unfold usagePct at hm
  split at hm
  · cases hm
  · cases hm
    apply Nat.div_le_of_le_mul
    calc totalUsed os * 100 * 100 ≤ totalAvail os * scale100 * 100 := Nat.mul_le_mul_right _ h

/-- More used resources, same available ones: the usage does not decrease. -/
theorem usagePct_mono (scale100 : Nat) (a b : List UsageOcc) (hav : totalAvail a = totalAvail b)
    (hu : totalUsed a ≤ totalUsed b) (m₁ m₂ : Nat) (h₁ : usagePct scale100 a = some m₁)
    (h₂ : usagePct scale100 b = some m₂) : m₁ ≤ m₂ := by
  unfold usagePct at h₁ h₂
  split at h₁ <;> try cases h₁
  split at h₂ <;> try cases h₂
  rw [hav]
  exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hu))

/-- Clauses 4.2.1.7.1 and 4.2.1.7.2: PDSCH or PUSCH PRB usage for MIMO, `Alpha` in
hundredths. -/
def prbUsageMimo (alpha100 : Nat) (os : List UsageOcc) : Option Nat := usagePct alpha100 os

/-- Clauses 4.2.1.7.3 and 4.2.1.7.4: usage based on the statistical MIMO layer: the factor
`beta` is the maximum of the `Lave` values (hundredths) measured over `T2`. -/
def prbUsageStat (laveOverT2 : List Nat) (os : List UsageOcc) : Option Nat :=
  usagePct (maxOf laveOverT2) os

/-- Clauses 4.2.1.7.5 and 4.2.1.7.6: enhanced usage with `LM(T) = sum_j Lmax_j / K(T)`, `K(T)`
the number of occasions where `Lmax_j ≠ 0`; `0` when `K(T) = 0`:
`used / (sum P * LM) * 100 = used * K * 100 / (sum P * sum Lmax)`. -/
def prbUsageEnhanced (os : List UsageOcc) : Option Nat :=
  let k := (os.filter fun o => o.lmax ≠ 0).length
  let lsum := (os.map UsageOcc.lmax).sum
  if k = 0 then some 0
  else if totalAvail os * lsum = 0 then none
  else some (totalUsed os * k * 100 / (totalAvail os * lsum))

/-- Clause 4.2.1.10.1, non-MIMO: `L_ij` "should be set to 1" and `Alpha` "should be set to
1.00" (100 hundredths). The input is the number of CCEs used by each UE at each occasion. -/
@[req "REQ-38314-4.2.1.10.1-001" "REQ-38314-4.2.1.10.1-003"]
def cceUsageNonMimo (os : List (Nat × List Nat)) : Option Nat :=
  usagePct 100 (os.map fun o => ⟨o.1, 0, o.2.map fun m => (m, 1)⟩)

/-- Clause 4.2.1.10.1, MIMO: `L_ij` is the number of layers; `Alpha` in 1.00-100.00. -/
def cceUsageMimo (alpha100 : Nat) (os : List UsageOcc) : Option Nat := usagePct alpha100 os

/-- Clause 4.2.1.10.2: `Lave(T) = sum M1_kj * L_kj / sum M1_kj` (hundredths), over the pairs
`(M1, L)` of every occasion. -/
def laveCce (ps : List (Nat × Nat)) : Option Nat :=
  let den := (ps.map (·.1)).sum
  if den = 0 then none else some ((ps.map fun p => p.1 * p.2).sum * 100 / den)

/-- Clause 4.2.1.10.2: PDCCH CCE usage based on statistical multi-UE spatial multiplexing:
`floor (sum M1 / (sum P * beta) * 100)`, `beta = max Lave` (hundredths). Each UE count is a
`(M1, 1)` pair so that `UsageOcc.used` is `sum M1`. -/
def cceUsageStat (laveOverT2 : List Nat) (os : List (Nat × List Nat)) : Option Nat :=
  usagePct (maxOf laveOverT2) (os.map fun o => ⟨o.1, 0, o.2.map fun m => (m, 1)⟩)

/-! ## PDCP packets in a split-DRB scenario (clause 4.2.1.8) -/

/-- The cell group a PDCP packet was sent over. -/
inductive CellGroup where
  | mcg | scg
  deriving DecidableEq, Repr

/-- A PDCP packet sent during the measurement period. -/
structure PdcpPacket where
  /-- Identification of the PDCP packet (the elements of the set `P` are distinct). -/
  id : Nat
  cg : CellGroup
  duplicated : Bool
  deriving DecidableEq, Repr

/-- Clause 4.2.1.8.1: `I(T, drbid) = |P(T, drbid)|`, the number of PDCP non-duplicated
packets sent over a cell group. -/
def nonDuplicatedCount (cg : CellGroup) (ps : List PdcpPacket) : Nat :=
  (ps.filter fun p => p.cg == cg && !p.duplicated).length

/-- Clause 4.2.1.8.2: the number of PDCP duplicated packets of the split-DRB. -/
def duplicatedCount (ps : List PdcpPacket) : Nat :=
  (ps.filter fun p => p.duplicated).length

/-! ## Total RAN delay in a split-DRB scenario (clause 4.2.1.9) -/

/-- Clauses 4.2.1.9.1 and 4.2.1.9.2: PDCP duplication enabled for the entire measurement
period: the total delay is the minimum of the delays on the MCG and on the SCG. -/
def splitDelayDup (mcg scg : Nat) : Nat := min mcg scg

/-- Clauses 4.2.1.9.3 and 4.2.1.9.4: duplication not enabled for the entire period: the
delay is the average of the two legs weighted by the number of non-duplicated packets of each
(`(I_MCG * M_MCG + I_SCG * M_SCG) / I`, floored); undefined without packets. -/
-- see AMB-9421
def splitDelayNoDup (iMcg mMcg iScg mScg : Nat) : Option Nat :=
  if iMcg + iScg = 0 then none else some ((iMcg * mMcg + iScg * mScg) / (iMcg + iScg))

theorem splitDelayDup_le (a b : Nat) : splitDelayDup a b ≤ a ∧ splitDelayDup a b ≤ b :=
  ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩

/-- The weighted delay lies between the delays of the two legs. -/
theorem splitDelayNoDup_between (iM mM iS mS m : Nat) (h : splitDelayNoDup iM mM iS mS = some m) :
    min mM mS ≤ m ∧ m ≤ max mM mS := by
  unfold splitDelayNoDup at h
  split at h
  · cases h
  · rename_i hne
    cases h
    have hp : 0 < iM + iS := by omega
    constructor
    · apply (Nat.le_div_iff_mul_le hp).mpr
      have h1 : min mM mS ≤ mM := Nat.min_le_left _ _
      have h2 : min mM mS ≤ mS := Nat.min_le_right _ _
      have := Nat.mul_le_mul_left iM h1
      have := Nat.mul_le_mul_left iS h2
      calc min mM mS * (iM + iS) = iM * min mM mS + iS * min mM mS := by
            rw [Nat.mul_comm, Nat.add_mul]
        _ ≤ iM * mM + iS * mS := by omega
    · apply Nat.div_le_of_le_mul
      have h1 : mM ≤ max mM mS := Nat.le_max_left _ _
      have h2 : mS ≤ max mM mS := Nat.le_max_right _ _
      have := Nat.mul_le_mul_left iM h1
      have := Nat.mul_le_mul_left iS h2
      calc iM * mM + iS * mS ≤ iM * max mM mS + iS * max mM mS := by omega
        _ = (iM + iS) * max mM mS := by rw [Nat.add_mul]

end FiveGLean.TS38314
