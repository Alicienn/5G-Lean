/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.314 clause 4: L2 measurements over explicit traces

Every measurement of TS 38.314 is an executable function over an explicit list of
samples (an observed trace). Units follow the specification: delays in units of 0.1 ms,
times in milliseconds, means of counts in units of 0.1, loss rates in packets per million.
Floors of the specification are natural number divisions. A mean over no sample is
undefined (the specification divides by the number of samples), so it is `none`.

This module holds the generic parts: the sampling period, the means and maxima, the delay
averages, the number of active UEs and of stored inactive UE contexts.
-/

namespace FiveGLean.TS38314

/-! ## Received random access preambles (clause 4.2.1.1) -/

/-- The category of a received random access preamble: the measurement is done separately
for dedicated preambles and for randomly selected preambles in the low and in the high range. -/
inductive PreambleKind where
  | dedicated | randomLow | randomHigh
  deriving DecidableEq, Repr

/-- A preamble received on a PRACH, with the RA type (4-step or 2-step) and the SSB it was
received in. -/
structure Preamble where
  kind : PreambleKind
  twoStep : Bool
  ssb : Nat
  deriving DecidableEq, Repr

/-- Clauses 4.2.1.1.1 and 4.2.1.1.2: the number of received preambles of a category during a
time period, per cell (`ssb = none`) or per SSB, for all RA types or for 4-step / 2-step
attempts only (`twoStep`). The unit of the measured value is [/s]: divide by the length of
the period (`receivedPerSecond`). -/
def receivedPreambles (kind : PreambleKind) (ssb : Option Nat) (ra : Option Bool)
    (ps : List Preamble) : Nat :=
  (ps.filter fun p => p.kind == kind && ssb.all (· == p.ssb) && ra.all (· == p.twoStep)).length

/-- The measurement in preambles per second, for a period of `tSec` seconds (floored). -/
def receivedPerSecond (tSec : Nat) (n : Nat) : Option Nat :=
  if tSec = 0 then none else some (n / tSec)

/-! ## Sampling (clauses 4.2.1.3 and 4.2.1.4) -/

/-- A sampling period `p` in milliseconds: the specification requires that "the sampling
period shall be at most 0.1 s". -/
@[req "REQ-38314-4.2.1.3.2-002" "REQ-38314-4.2.1.3.3-002" "REQ-38314-4.2.1.3.4-002" "REQ-38314-4.2.1.3.5-002" "REQ-38314-4.2.1.3.6-002" "REQ-38314-4.2.1.3.7-002" "REQ-38314-4.2.1.3.8-002" "REQ-38314-4.2.1.3.9-002" "REQ-38314-4.2.1.3.9-004" "REQ-38314-4.2.1.3.9-006" "REQ-38314-4.2.1.3.9-008" "REQ-38314-4.2.1.3.9-010" "REQ-38314-4.2.1.3.9-012" "REQ-38314-4.2.1.3.9-014" "REQ-38314-4.2.1.3.9-016" "REQ-38314-4.2.1.3.9-018" "REQ-38314-4.2.1.4.2-002" "REQ-38314-4.2.1.4.3-002"]
structure Period where
  /-- The period in milliseconds. -/
  ms : Nat
  /-- A period is not zero. -/
  pos : 0 < ms
  /-- At most 0.1 s. -/
  le : ms ≤ 100

/-- The sampling occasions during a time period `T` (milliseconds): one every `p`
(`I(T,p)` is the length of the list). -/
@[req "REQ-38314-4.2.1.3.2-001" "REQ-38314-4.2.1.3.3-001" "REQ-38314-4.2.1.3.4-001" "REQ-38314-4.2.1.3.5-001" "REQ-38314-4.2.1.3.6-001" "REQ-38314-4.2.1.3.7-001" "REQ-38314-4.2.1.3.8-001" "REQ-38314-4.2.1.3.9-001" "REQ-38314-4.2.1.3.9-003" "REQ-38314-4.2.1.3.9-005" "REQ-38314-4.2.1.3.9-007" "REQ-38314-4.2.1.3.9-009" "REQ-38314-4.2.1.3.9-011" "REQ-38314-4.2.1.3.9-013" "REQ-38314-4.2.1.3.9-015" "REQ-38314-4.2.1.3.9-017" "REQ-38314-4.2.1.4.2-001" "REQ-38314-4.2.1.4.3-001"]
def sampleInstants (T : Nat) (p : Period) : List Nat :=
  (List.range (T / p.ms)).map (· * p.ms)

theorem sampleInstants_length (T : Nat) (p : Period) : (sampleInstants T p).length = T / p.ms := by
  simp [sampleInstants]

/-- Two consecutive sampling occasions are exactly `p` apart. -/
theorem sampleInstants_get (T : Nat) (p : Period) (i : Nat) (h : i < (sampleInstants T p).length) :
    (sampleInstants T p)[i] = i * p.ms := by
  simp [sampleInstants]

/-! ## Means and maxima -/

/-- The sum of a list is at most its length times a bound on every element. -/
theorem sum_le_length_mul (l : List Nat) (B : Nat) (h : ∀ x ∈ l, x ≤ B) : l.sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.length_cons]
    have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have := h x (List.mem_cons_self ..)
    rw [Nat.succ_mul]; omega

/-- A lower bound on every element bounds the sum from below. -/
theorem length_mul_le_sum (l : List Nat) (B : Nat) (h : ∀ x ∈ l, B ≤ x) : l.length * B ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.length_cons]
    have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have := h x (List.mem_cons_self ..)
    rw [Nat.succ_mul]; omega

/-- `floor(sum / I)`: the mean of integer samples (clauses 4.2.1.2.x, 4.2.1.4.2). -/
-- see AMB-9421
def meanFloor (l : List Nat) : Option Nat :=
  if l = [] then none else some (l.sum / l.length)

/-- `floor(sum / I * 10) / 10` in units of 0.1: the mean of counts (clause 4.2.1.3). -/
-- see AMB-9421
def meanTenths (l : List Nat) : Option Nat :=
  if l = [] then none else some (l.sum * 10 / l.length)

/-- `max_T(N(i))`: the maximum of the samples (0 when there is none). -/
def maxOf (l : List Nat) : Nat := l.foldl max 0

theorem le_maxOf (l : List Nat) (x : Nat) (h : x ∈ l) : x ≤ maxOf l := by
  unfold maxOf
  have key : ∀ (l : List Nat) (a : Nat), a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a := by
    intro l; induction l with
    | nil => intro a; simp
    | cons y ys ih =>
      intro a
      obtain ⟨h1, h2⟩ := ih (max a y)
      refine ⟨Nat.le_trans (Nat.le_max_left a y) h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.le_trans (Nat.le_max_right a x) h1
      · exact h2 x hx
  exact (key l 0).2 x h

theorem maxOf_le (l : List Nat) (B : Nat) (h : ∀ x ∈ l, x ≤ B) : maxOf l ≤ B := by
  unfold maxOf
  have key : ∀ (l : List Nat) (a : Nat), a ≤ B → (∀ x ∈ l, x ≤ B) → l.foldl max a ≤ B := by
    intro l; induction l with
    | nil => intro a ha _; exact ha
    | cons y ys ih =>
      intro a ha hl
      exact ih (max a y) (Nat.max_le.mpr ⟨ha, hl y (List.mem_cons_self ..)⟩)
        (fun x hx => hl x (List.mem_cons_of_mem _ hx))
  exact key l 0 (Nat.zero_le _) h

/-- A mean in tenths is at most ten times the largest sample. -/
theorem meanTenths_le (l : List Nat) (B : Nat) (h : ∀ x ∈ l, x ≤ B) (m : Nat)
    (hm : meanTenths l = some m) : m ≤ 10 * B := by
  unfold meanTenths at hm
  split at hm
  · cases hm
  · rename_i hne
    cases hm
    have hl : 0 < l.length := (by cases l with | nil => exact absurd rfl hne | cons x xs => simp)
    apply Nat.div_le_of_le_mul
    have := sum_le_length_mul l B h
    calc l.sum * 10 ≤ l.length * B * 10 := Nat.mul_le_mul_right _ this
      _ = l.length * (10 * B) := by rw [Nat.mul_assoc, Nat.mul_comm B 10]

/-- A mean in tenths is at least ten times the smallest sample. -/
theorem le_meanTenths (l : List Nat) (B : Nat) (h : ∀ x ∈ l, B ≤ x) (m : Nat)
    (hm : meanTenths l = some m) : 10 * B ≤ m := by
  unfold meanTenths at hm
  split at hm
  · cases hm
  · rename_i hne
    cases hm
    have hl : 0 < l.length := (by cases l with | nil => exact absurd rfl hne | cons x xs => simp)
    apply (Nat.le_div_iff_mul_le hl).mpr
    have := length_mul_le_sum l B h
    calc 10 * B * l.length = l.length * B * 10 := by
          rw [Nat.mul_comm 10 B, Nat.mul_assoc, Nat.mul_comm 10 l.length, ← Nat.mul_assoc,
            Nat.mul_comm B l.length]
      _ ≤ l.sum * 10 := Nat.mul_le_mul_right _ this

/-- An integer mean is at most the largest sample. -/
theorem meanFloor_le (l : List Nat) (B : Nat) (h : ∀ x ∈ l, x ≤ B) (m : Nat)
    (hm : meanFloor l = some m) : m ≤ B := by
  unfold meanFloor at hm
  split at hm
  · cases hm
  · rename_i hne
    cases hm
    apply Nat.div_le_of_le_mul
    exact sum_le_length_mul l B h

/-- An integer mean is at least the smallest sample. -/
theorem le_meanFloor (l : List Nat) (B : Nat) (h : ∀ x ∈ l, B ≤ x) (m : Nat)
    (hm : meanFloor l = some m) : B ≤ m := by
  unfold meanFloor at hm
  split at hm
  · cases hm
  · rename_i hne
    cases hm
    have hl : 0 < l.length := (by cases l with | nil => exact absurd rfl hne | cons x xs => simp)
    apply (Nat.le_div_iff_mul_le hl).mpr
    rw [Nat.mul_comm]; exact length_mul_le_sum l B h

/-- Monotonicity of the mean: raising every sample cannot lower it. -/
theorem meanFloor_mono (l₁ l₂ : List Nat) (hlen : l₁.length = l₂.length)
    (hle : ∀ i (h₁ : i < l₁.length) (h₂ : i < l₂.length), l₁[i] ≤ l₂[i]) (m₁ m₂ : Nat)
    (h₁ : meanFloor l₁ = some m₁) (h₂ : meanFloor l₂ = some m₂) : m₁ ≤ m₂ := by
  have hs : ∀ (a b : List Nat), a.length = b.length →
      (∀ i (h₁ : i < a.length) (h₂ : i < b.length), a[i] ≤ b[i]) → a.sum ≤ b.sum := by
    intro a
    induction a with
    | nil => intro b hb _; cases b <;> simp_all
    | cons x xs ih =>
      intro b hb hl
      cases b with
      | nil => simp at hb
      | cons y ys =>
        simp only [List.sum_cons]
        have h0 := hl 0 (by simp) (by simp)
        simp at h0
        have := ih ys (by simpa using hb) (fun i h1 h2 => by
          have := hl (i + 1) (by simpa using h1) (by simpa using h2); simpa using this)
        omega
  unfold meanFloor at h₁ h₂
  split at h₁ <;> try cases h₁
  split at h₂ <;> try cases h₂
  rename_i hne
  rw [← hlen]
  exact Nat.div_le_div_right (hs l₁ l₂ hlen hle)

/-! ## Granularity: per DRB per UE (clause 4.2.1.2.1) -/

/-- A measured value tagged with the UE and the DRB it belongs to. -/
structure PerDrbUe (α : Type) where
  ue : Nat
  drb : Nat
  val : α

/-- The measurements of one DRB of one UE: the delay measurements "should be measured per
DRB per UE". -/
@[req "REQ-38314-4.2.1.2.1-001" "REQ-38314-4.2.1.2.1-002"]
def forDrbUe {α : Type} (ue drb : Nat) (xs : List (PerDrbUe α)) : List α :=
  (xs.filter fun x => x.ue == ue && x.drb == drb).map (·.val)

/-! ## Packet delay (clause 4.2.1.2) -/

/-- Two points in time (units of 0.1 ms) between which a delay is measured. -/
structure Interval where
  start : Nat
  finish : Nat
  deriving DecidableEq, Repr

/-- The delay of an interval. -/
def Interval.len (i : Interval) : Nat := i.finish - i.start

/-- The average (arithmetic mean, floored) delay of the intervals, in units of 0.1 ms:
`floor (sum (tEnd(i) - tStart(i)) / I(T))`. Instances: the over-the-air delay in the UL
(`tSched` to `tSucc`, clause 4.2.1.2.2), the RLC delay in the UL (`tReceiv` to `tSent`,
4.2.1.2.3) and the PDCP re-ordering delay in the UL (`tReceiv` to `tSent`, 4.2.1.2.4). -/
def avgDelay (is : List Interval) : Option Nat := meanFloor (is.map Interval.len)

/-- Clause 4.2.1.2.1: if the network disables the PDCP re-ordering function, the average PDCP
re-ordering delay (D2.4) is set to 0. -/
@[req "REQ-38314-4.2.1.2.1-003"]
def pdcpReorderingDelay (reorderingEnabled : Bool) (is : List Interval) : Option Nat :=
  if reorderingEnabled then avgDelay is else some 0

/-- Clause 4.3.1.1: UL PDCP packet average delay, "1 s if the actual value is larger than 1 s"
(10000 units of 0.1 ms). -/
def ulPdcpAvgDelay (is : List Interval) : Option Nat := (avgDelay is).map (min 10000)

theorem avgDelay_le (is : List Interval) (B : Nat) (h : ∀ i ∈ is, i.len ≤ B) (m : Nat)
    (hm : avgDelay is = some m) : m ≤ B :=
  meanFloor_le _ B (fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; exact h i hi) m hm

theorem le_avgDelay (is : List Interval) (B : Nat) (h : ∀ i ∈ is, B ≤ i.len) (m : Nat)
    (hm : avgDelay is = some m) : B ≤ m :=
  le_meanFloor _ B (fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; exact h i hi) m hm

theorem ulPdcpAvgDelay_le (is : List Interval) (m : Nat) (h : ulPdcpAvgDelay is = some m) :
    m ≤ 10000 := by
  unfold ulPdcpAvgDelay at h
  cases hh : avgDelay is with
  | none => simp [hh] at h
  | some v => simp [hh] at h; omega

theorem pdcpReorderingDelay_disabled (is : List Interval) :
    pdcpReorderingDelay false is = some 0 := rfl

/-! ## Number of active UEs (clause 4.2.1.3) -/

/-- What the gNB knows about a UE at a sampling occasion for one DRB class (DRBs mapped with
the same 5QI): whether there is data available for transmission. -/
structure UeSample where
  ue : Nat
  drb : Nat
  /-- Data available for transmission in the UL. -/
  ul : Bool
  /-- Data available for transmission in the DL (including data whose HARQ transmission has
  not yet terminated). -/
  dl : Bool
  deriving DecidableEq, Repr

/-- The direction of the activity counted. -/
inductive Dir where
  | ul | dl | either
  deriving DecidableEq, Repr

/-- The sample shows activity in the direction. -/
def UeSample.active (d : Dir) (s : UeSample) : Bool :=
  match d with
  | .ul => s.ul
  | .dl => s.dl
  | .either => s.ul || s.dl

/-- The number of active UEs at one sampling occasion, `N(i, drbid)` for a DRB class or
`N(i)` for the whole cell. Each UE is counted once. -/
-- see AMB-9423
def activeUes (d : Dir) (drb : Option Nat) (occ : List UeSample) : Nat :=
  ((occ.filter fun s => s.active d && (drb.all (· == s.drb))).map (·.ue)).eraseDups.length

/-- Mean number of active UEs in units of 0.1 (clauses 4.2.1.3.2, 4.2.1.3.4, 4.2.1.3.6,
4.2.1.3.8 and the RRC_INACTIVE variants). The sampling period is a `Period`. -/
def meanActiveUes (d : Dir) (drb : Option Nat) (occs : List (List UeSample)) : Option Nat :=
  meanTenths (occs.map (activeUes d drb))

/-- Maximum number of active UEs (clauses 4.2.1.3.3, 4.2.1.3.5, 4.2.1.3.7, 4.2.1.3.9 and the
RRC_INACTIVE variants). -/
def maxActiveUes (d : Dir) (drb : Option Nat) (occs : List (List UeSample)) : Nat :=
  maxOf (occs.map (activeUes d drb))

/-! ## Stored inactive UE contexts (clause 4.2.1.4) -/

/-- Mean number of stored inactive UE contexts, an integer (clause 4.2.1.4.2). -/
def meanInactiveContexts (ns : List Nat) : Option Nat := meanFloor ns

/-- Maximum number of stored inactive UE contexts (clause 4.2.1.4.3). -/
def maxInactiveContexts (ns : List Nat) : Nat := maxOf ns

/-! ## Measurements tied to the sampling period (clauses 4.2.1.3 and 4.2.1.4) -/

/-- The mean number of active UEs over a time period of `T` ms sampled every `p`: the
occasions are `sampleInstants T p` and `obs t` are the UE samples observed at the instant `t`. -/
def meanActiveUesOver (d : Dir) (drb : Option Nat) (T : Nat) (p : Period)
    (obs : Nat → List UeSample) : Option Nat :=
  meanActiveUes d drb ((sampleInstants T p).map obs)

/-- The maximum number of active UEs over a time period `T` sampled every `p`. -/
def maxActiveUesOver (d : Dir) (drb : Option Nat) (T : Nat) (p : Period)
    (obs : Nat → List UeSample) : Nat :=
  maxActiveUes d drb ((sampleInstants T p).map obs)

/-- The mean number of stored inactive UE contexts over `T` sampled every `p`. -/
def meanInactiveContextsOver (T : Nat) (p : Period) (n : Nat → Nat) : Option Nat :=
  meanInactiveContexts ((sampleInstants T p).map n)

/-- The maximum number of stored inactive UE contexts over `T` sampled every `p`. -/
def maxInactiveContextsOver (T : Nat) (p : Period) (n : Nat → Nat) : Nat :=
  maxInactiveContexts ((sampleInstants T p).map n)

end FiveGLean.TS38314
