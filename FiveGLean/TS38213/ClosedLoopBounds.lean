/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.PowerControl

/-!
# TS 38.213 clauses 7.1.1, 7.2.1, 7.3.1: the closed loop does not wind up

An accumulating power control loop that keeps adding "power up" commands while the UE already
transmits at its maximum would drift far above the maximum, and then need as many "power down"
commands before the transmit power moves at all. The accumulation rule of the clause prevents
this: at maximum power positive commands are not accumulated, at minimum power negative ones are
not (`adjState`).

Here the loop is run command after command, the two conditions being evaluated on the power the
UE actually computes: `base + f` before the limits, where `base` gathers the open loop terms. The
theorems show that the state stays within one command of the two limits however long the gNB
keeps pushing, and that at the limit the opposite command takes effect immediately.
-/

namespace FiveGLean.TS38213.ClosedLoopBounds

open FiveGLean.TS38213

/-- One accumulation step with the limit conditions of the previous occasion: the UE has reached
maximum power when `base + f` is at least `pmax`, minimum power when it is at most `pmin`. -/
def step (base pmin pmax f delta : Int) : Int :=
  adjState true f delta (decide (pmax ≤ base + f)) (decide (base + f ≤ pmin))

/-- The loop over the commands of successive occasions, in milli-dB. -/
def run (base pmin pmax f : Int) (deltas : List Int) : Int :=
  deltas.foldl (step base pmin pmax) f

/-- The unlimited power `base + f` is less than `up` above the maximum and less than `down`
below the minimum. -/
def Near (base pmin pmax up down f : Int) : Prop :=
  pmin - down < base + f ∧ base + f < pmax + up

private theorem step_near (base pmin pmax up down f delta : Int) (h1 : delta ≤ up) (h2 : -down ≤ delta)
    (h : Near base pmin pmax up down f) : Near base pmin pmax up down (step base pmin pmax f delta) := by
  unfold Near at *
  unfold step adjState
  simp only [ite_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  split <;> omega

/-- **No wind-up.** Whatever the sequence of commands, each between `-down` and `up`, a state that
starts near the power limits stays near them. -/
theorem run_near (base pmin pmax up down f : Int) (deltas : List Int)
    (hd : ∀ d ∈ deltas, -down ≤ d ∧ d ≤ up)
    (h : Near base pmin pmax up down f) :
    Near base pmin pmax up down (run base pmin pmax f deltas) := by
  induction deltas generalizing f with
  | nil => exact h
  | cons d t ih =>
    have hd0 := hd d (List.mem_cons_self ..)
    exact ih _ (fun x hx => hd x (List.mem_cons_of_mem _ hx))
      (step_near base pmin pmax up down f d hd0.2 hd0.1 h)

/-- The accumulated commands of Tables 7.1.1-1 and 7.2.1-1, in milli-dB, lie between -1 dB and
3 dB. -/
theorem tpcAccumulated_range (field : Nat) (d : Int) (h : tpcAccumulated field = some d) :
    -1000 ≤ 1000 * d ∧ 1000 * d ≤ 3000 := by
  unfold tpcAccumulated at h
  split at h <;> simp at h <;> omega

/-- With the commands of the tables, the power before limiting never exceeds the maximum by 3 dB
or more, and never falls 1 dB or more below the minimum. -/
theorem run_tpc_near (base pmin pmax f : Int) (fields : List Nat)
    (h : Near base pmin pmax 3000 1000 f) :
    Near base pmin pmax 3000 1000 (run base pmin pmax f
      (fields.filterMap fun x => (tpcAccumulated x).map (1000 * ·))) := by
  refine run_near base pmin pmax 3000 1000 f _ (fun d hd => ?_) h
  obtain ⟨x, _, hx⟩ := List.mem_filterMap.1 hd
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hx
  exact tpcAccumulated_range x v hv

/-- At maximum power a "power down" command takes effect at once. -/
theorem step_down_at_max (base pmin pmax f delta : Int) (hmm : pmin < pmax)
    (h : pmax ≤ base + f) (hd : delta < 0) : step base pmin pmax f delta = f + delta := by
  unfold step adjState
  simp only [ite_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  split <;> omega

/-- At minimum power a "power up" command takes effect at once. -/
theorem step_up_at_min (base pmin pmax f delta : Int) (hmm : pmin < pmax)
    (h : base + f ≤ pmin) (hd : 0 < delta) : step base pmin pmax f delta = f + delta := by
  unfold step adjState
  simp only [ite_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  split <;> omega

end FiveGLean.TS38213.ClosedLoopBounds
