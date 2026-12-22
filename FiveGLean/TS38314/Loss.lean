/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38314.Basic

/-!
# TS 38.314 clauses 4.2.1.5 and 4.3.1.2: packet loss and excess delay

* Packet Uu loss rate in the DL per DRB per UE (clause 4.2.1.5.1), with and without
  delay threshold (4.2.1.5.2), in packets lost per million transmitted, computed from the
  outcome of each RLC SDU.
* UL PDCP excess packet delay (clause 4.3.1.2): the ratio of SDUs whose queueing delay
  exceeds the configured threshold, and its mapping to a 5-bit reported value
  (clause 4.3.1.2.1, table 4.3.1.2.1-1, 32 levels).
-/

namespace FiveGLean.TS38314

/-! ## Packet Uu loss rate -/

/-- The outcome of one DL RLC SDU of a DRB during the measurement period `T`. -/
structure SduOutcome where
  /-- At least a part has been transmitted over the air. -/
  sentOverAir : Bool
  /-- It has been transmitted over the air and positively acknowledged. -/
  acked : Bool
  /-- It was decided during `T` that no more transmission attempts will be done. -/
  gaveUp : Bool
  /-- Transmission of the packet might continue in another cell. -/
  mayContinueElsewhere : Bool
  /-- The DL delay of the RLC SDU (in the unit of the delay threshold). -/
  delay : Nat
  deriving DecidableEq, Repr

/-- `Dloss(T, drbid)`: SDUs at least partly transmitted but not positively acknowledged for
which no more attempts will be done. "If transmission of a packet might continue in another
cell, it shall not be included in this count." -/
@[req "REQ-38314-4.2.1.5.1-001" "REQ-38314-4.2.1.5.2-001"]
def dloss (xs : List SduOutcome) : Nat :=
  (xs.filter fun x => x.sentOverAir && !x.acked && x.gaveUp && !x.mayContinueElsewhere).length

/-- `N(T, drbid)`: SDUs transmitted over the air and positively acknowledged. -/
def nAcked (xs : List SduOutcome) : Nat :=
  (xs.filter fun x => x.sentOverAir && x.acked).length

/-- `Dexd(T, drbid)`: acknowledged SDUs whose DL delay is more than the delay threshold. -/
def dexd (thr : Nat) (xs : List SduOutcome) : Nat :=
  (xs.filter fun x => x.sentOverAir && x.acked && thr < x.delay).length

/-- `N_dt(T, drbid)`: acknowledged SDUs delayed no more than the delay threshold. -/
def nDt (thr : Nat) (xs : List SduOutcome) : Nat :=
  (xs.filter fun x => x.sentOverAir && x.acked && x.delay ≤ thr).length

/-- Clause 4.2.1.5.1: `floor (Dloss * 10^6 / (N + Dloss))`; undefined without any packet. -/
def lossRate (dl n : Nat) : Option Nat :=
  if n + dl = 0 then none else some (dl * 1000000 / (n + dl))

/-- Clause 4.2.1.5.2: `floor ((Dloss + Dexd) * 10^6 / (N_dt + Dloss + Dexd))`. -/
def lossRateDt (dl dexd ndt : Nat) : Option Nat :=
  if ndt + dl + dexd = 0 then none else some ((dl + dexd) * 1000000 / (ndt + dl + dexd))

/-- The loss rate of the outcomes of a DRB. -/
def packetUuLossRate (xs : List SduOutcome) : Option Nat := lossRate (dloss xs) (nAcked xs)

/-- The loss rate with delay threshold of the outcomes of a DRB. -/
def packetUuLossRateDt (thr : Nat) (xs : List SduOutcome) : Option Nat :=
  lossRateDt (dloss xs) (dexd thr xs) (nDt thr xs)

theorem lossRate_le (dl n m : Nat) (h : lossRate dl n = some m) : m ≤ 1000000 := by
  unfold lossRate at h
  split at h
  · cases h
  · rename_i hne
    cases h
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm (n + dl), Nat.mul_comm dl]
    exact Nat.mul_le_mul_left _ (by omega)

theorem lossRate_zero (n : Nat) (hn : 0 < n) : lossRate 0 n = some 0 := by
  simp only [lossRate, Nat.add_zero, Nat.zero_mul, Nat.zero_div]
  rw [ite_eq_right (by omega)]

theorem lossRate_all_lost (dl : Nat) (hd : 0 < dl) : lossRate dl 0 = some 1000000 := by
  have : dl * 1000000 / (0 + dl) = 1000000 := by
    rw [Nat.zero_add, Nat.mul_comm]; exact Nat.mul_div_cancel _ hd
  unfold lossRate
  rw [ite_eq_right (by omega), this]

/-- More lost packets, same acknowledged packets: the loss rate does not decrease. -/
theorem lossRate_mono (d₁ d₂ n m₁ m₂ : Nat) (h : d₁ ≤ d₂) (h₁ : lossRate d₁ n = some m₁)
    (h₂ : lossRate d₂ n = some m₂) : m₁ ≤ m₂ := by
  unfold lossRate at h₁ h₂
  split at h₁ <;> try cases h₁
  split at h₂ <;> try cases h₂
  rename_i a b
  by_cases hz : n + d₁ = 0
  · exfalso; exact a hz
  have hp : 0 < n + d₁ := by omega
  have hq : 0 < n + d₂ := by omega
  apply (Nat.le_div_iff_mul_le hq).mpr
  have h1 := Nat.div_mul_le_self (d₁ * 1000000) (n + d₁)
  have h2 : (d₁ * 1000000 / (n + d₁)) * (n + d₂) * (n + d₁) ≤ d₂ * 1000000 * (n + d₁) := by
    calc (d₁ * 1000000 / (n + d₁)) * (n + d₂) * (n + d₁)
        = ((d₁ * 1000000 / (n + d₁)) * (n + d₁)) * (n + d₂) := by
          rw [Nat.mul_assoc, Nat.mul_comm (n + d₂), ← Nat.mul_assoc]
      _ ≤ (d₁ * 1000000) * (n + d₂) := Nat.mul_le_mul_right _ h1
      _ ≤ d₂ * 1000000 * (n + d₁) := by
          have : d₁ * (n + d₂) ≤ d₂ * (n + d₁) := by
            rw [Nat.mul_add, Nat.mul_add]
            have := Nat.mul_le_mul_right n h
            have := Nat.mul_comm d₁ d₂
            omega
          calc d₁ * 1000000 * (n + d₂) = d₁ * (n + d₂) * 1000000 := by
                rw [Nat.mul_right_comm]
            _ ≤ d₂ * (n + d₁) * 1000000 := Nat.mul_le_mul_right _ this
            _ = d₂ * 1000000 * (n + d₁) := by rw [Nat.mul_right_comm]
  exact Nat.le_of_mul_le_mul_right h2 hp

/-- The acknowledged SDUs split into those within and those beyond the delay threshold. -/
theorem nAcked_split (thr : Nat) (xs : List SduOutcome) : nAcked xs = nDt thr xs + dexd thr xs := by
  unfold nAcked nDt dexd
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases x with
    | mk a b c d e =>
      rcases Nat.lt_or_ge thr e with hh | hh
      · have h2 : ¬ e ≤ thr := Nat.not_le.mpr hh
        cases a <;> cases b <;> simp [hh, h2] at ih ⊢ <;> omega
      · have h2 : ¬ thr < e := Nat.not_lt.mpr hh
        cases a <;> cases b <;> simp [hh, h2] at ih ⊢ <;> omega

/-- The loss rate with delay threshold counts every lost packet of the plain loss rate (it
adds the late ones), so it is never lower. -/
theorem lossRateDt_ge (thr : Nat) (xs : List SduOutcome) (m m' : Nat)
    (h : packetUuLossRate xs = some m) (h' : packetUuLossRateDt thr xs = some m') : m ≤ m' := by
  unfold packetUuLossRate lossRate at h
  unfold packetUuLossRateDt lossRateDt at h'
  have hs := nAcked_split thr xs
  split at h <;> try cases h
  split at h' <;> try cases h'
  rename_i a b
  have hden : nAcked xs + dloss xs = nDt thr xs + dloss xs + dexd thr xs := by omega
  rw [hden]
  exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

/-! ## UL PDCP excess packet delay (clause 4.3.1.2) -/

/-- `nExcess(T, drbid)`: SDUs whose UL queueing delay `tDeliv - tArrival` exceeds the
configured `delayThreshold` (TS 38.331). -/
@[req "REQ-38314-4.3.1.2.1-001"]
def nExcess (delayThreshold : Nat) (is : List Interval) : Nat :=
  (is.filter fun i => delayThreshold < i.len).length

/-- `nTotal(T, drbid)`: the SDUs measured. -/
def nTotal (is : List Interval) : Nat := is.length

/-- Table 4.3.1.2.1-1: the upper bounds of the 32 levels of the EXCESS DELAY RATIO, in
thousandths of a percent (level k: the ratio is above the bound of level k-1 and at most the
bound of level k; level 0 starts above 0). -/
def levelBounds : List Nat :=
  [79, 100, 126, 158, 199, 251, 316, 398, 501, 631, 794, 1000, 1259, 1585, 1995, 2511, 3161,
   3980, 5011, 6309, 7943, 10000, 12589, 15849, 19953, 25119, 31623, 39811, 50119, 63096,
   79433, 100000]

theorem levelBounds_length : levelBounds.length = 32 := by decide
theorem levelBounds_sorted : levelBounds.Pairwise (· < ·) := by decide

/-- Clause 4.3.1.2.1: the reported EXCESS DELAY RATIO level (the 5-bit value): the number of
levels whose upper bound is below the ratio `nExcess / nTotal` (in percent). The ratio must
be in the range `0 < ratio ≤ 100 %`; otherwise nothing is reported (`none`). -/
-- see AMB-9422
@[req "REQ-38314-4.3.1.2.1-002"]
def excessDelayLevel (nEx nTot : Nat) : Option Nat :=
  if 0 < nEx ∧ nEx ≤ nTot then
    some (levelBounds.countP fun b => b * nTot < nEx * 100000)
  else none

/-- The report of a measurement period: the ratio of SDUs exceeding the threshold among the
SDUs received, mapped to its level. -/
def ulPdcpExcessReport (delayThreshold : Nat) (is : List Interval) : Option Nat :=
  excessDelayLevel (nExcess delayThreshold is) (nTotal is)

/-- Every ratio in `0 < ratio ≤ 100 %` has a level below 32 (a 5-bit value). -/
theorem excessDelayLevel_lt (nEx nTot : Nat) (m : Nat) (h : excessDelayLevel nEx nTot = some m) :
    m < 32 := by
  unfold excessDelayLevel at h
  split at h
  · rename_i hr
    simp only [Option.some.injEq] at h
    subst h
    rw [List.countP_eq_length_filter]
    have : (levelBounds.filter fun b => decide (b * nTot < nEx * 100000)).length < levelBounds.length := by
      rw [List.length_filter_lt_length_iff_exists]
      refine ⟨100000, by simp [levelBounds], ?_⟩
      simp only [decide_eq_true_eq, Nat.not_lt]
      have := hr.2
      calc nEx * 100000 = 100000 * nEx := Nat.mul_comm _ _
        _ ≤ 100000 * nTot := Nat.mul_le_mul_left _ this
    rw [levelBounds_length] at this; exact this
  · cases h

/-- A larger ratio never gets a smaller level. -/
theorem excessDelayLevel_mono (a b nTot m₁ m₂ : Nat) (hab : a ≤ b)
    (h₁ : excessDelayLevel a nTot = some m₁) (h₂ : excessDelayLevel b nTot = some m₂) : m₁ ≤ m₂ := by
  unfold excessDelayLevel at h₁ h₂
  split at h₁ <;> try cases h₁
  split at h₂ <;> try cases h₂
  apply List.countP_mono_left
  intro x _ hx
  have : a * 100000 ≤ b * 100000 := Nat.mul_le_mul_right _ hab
  simp only [decide_eq_true_eq] at hx ⊢
  exact Nat.lt_of_lt_of_le hx this

/-- No excess, nothing to report (the ratio must be above 0). -/
theorem excessDelayLevel_zero (nTot : Nat) : excessDelayLevel 0 nTot = none := by
  unfold excessDelayLevel
  rw [ite_eq_right (by omega)]

end FiveGLean.TS38314
