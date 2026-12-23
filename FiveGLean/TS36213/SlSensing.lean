/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36213.SlPools
import Mathlib.Data.Nat.Find

/-!
# TS 36.213 clause 14.1.1.6: sidelink sensing and resource reporting

Candidate single-subframe resources, the sensing window, the two exclusion steps (subframes not
monitored, reservations above the RSRP threshold), the 3 dB loop that raises the thresholds
until a fifth of the candidates remain, and the ranking by S-RSSI.

The threshold loop only ends when the subframes not monitored leave at least a fifth of the
candidates: raising the thresholds cannot bring back an unmonitored resource (AMB-3621311).
-/

namespace FiveGLean.TS36213.Sl

/-! ### Candidates and sensing window -/

/-- The candidate single-subframe resources: `L` contiguous sub-channels of the `nSub` of the
pool, in each subframe of the selection window. `(x, y)` is the first sub-channel and the
subframe. -/
@[req "REQ-36213-14.1.1.6-001" "REQ-36213-14.1.1.6-003" "REQ-36213-14.1.1.6-022"
  "REQ-36213-14.1.1.6-032"]
def candidates (nSub l : Nat) (subframes : List Nat) : List (Nat × Nat) :=
  subframes.flatMap fun y => (List.range (nSub + 1 - l)).map fun x => (x, y)

/-- `M_total` is the number of subframes times the number of sub-channel positions. -/
theorem candidates_length (nSub l : Nat) (s : List Nat) :
    (candidates nSub l s).length = s.length * (nSub + 1 - l) := by
  induction s with
  | nil => simp [candidates]
  | cons y s ih =>
    simp only [candidates, List.flatMap_cons, List.length_append, List.length_map,
      List.length_range, List.length_cons, Nat.add_mul, Nat.one_mul] at ih ⊢
    omega

/-- The selection window `[n + T1, n + T2]` the UE picks: `T1 ≤ 4`, and `T2` between the
configured minimum of the priority (else 20) and 100, within the latency requirement
(`latency` subframes). -/
@[req "REQ-36213-14.1.1.6-004" "REQ-36213-14.1.1.6-033"]
def windowOk (t1 t2 : Nat) (t2Min : Option Nat) (latency : Nat) : Bool :=
  decide (t1 ≤ 4 ∧ t2Min.getD 20 ≤ t2 ∧ t2 ≤ 100 ∧ t2 ≤ latency)

/-- With partial sensing the UE also picks at least `minNumCandidateSF` subframes of the
window. -/
@[req "REQ-36213-14.1.1.6-020" "REQ-36213-14.1.1.6-021"]
def partialWindowOk (window chosen : List Nat) (minCandidateSf : Nat) : Bool :=
  decide (minCandidateSf ≤ chosen.length) && chosen.all (window.contains ·)

/-- The sensing window: the `10 P_step` pool subframes before `n'`, except those in which the
UE transmitted. -/
@[req "REQ-36213-14.1.1.6-005" "REQ-36213-14.1.1.6-006"]
def monitored (n pStep : Nat) (ownTx : Nat → Bool) : List Nat :=
  ((List.range (10 * pStep)).map fun i => n - 10 * pStep + i).filter fun t => !ownTx t

/-- With partial sensing, subframe `y - k P_step` is monitored for each candidate subframe `y`
when bit `k` of `gapCandidateSensing` is 1. -/
@[req "REQ-36213-14.1.1.6-023" "REQ-36213-14.1.1.6-024"]
def partialMonitored (pStep : Nat) (gapBits : List Bool) (ys : List Nat) : List Nat :=
  ys.flatMap fun y => (List.range gapBits.length).filterMap fun i =>
    if gapBits.getD i false then some (y - (i + 1) * pStep) else none

/-! ### Exclusion -/

/-- The number of periods considered for a reservation of period `p` subframes: `1 / k` when
`p = k P_step` is shorter than `P_step` and recent enough (`age ≤ p + extra`), else 1. `extra`
is `P_step` with partial sensing and 0 without. -/
@[req "REQ-36213-14.1.1.6-010" "REQ-36213-14.1.1.6-015" "REQ-36213-14.1.1.6-029"]
def qCount (pStep p age extra : Nat) : Nat :=
  if p < pStep ∧ age ≤ p + extra then pStep / p else 1

/-- A candidate at subframe `y` repeating every `pTx` collides with the unmonitored subframe
`z` for a reservation period `p`: `y + j pTx = z + q p` for some `j < C_resel`, `1 ≤ q ≤ Q`. -/
@[req "REQ-36213-14.1.1.6-008" "REQ-36213-14.1.1.6-009"]
def hitsUnmonitored (pStep pTx cResel nPrime y z p : Nat) : Bool :=
  (List.range cResel).any fun j =>
    (List.range (qCount pStep p (nPrime - z) 0)).any fun q => y + j * pTx == z + (q + 1) * p

/-- A candidate overlaps the periodic repetitions of a received reservation of period `p`
made in subframe `m`: subframes `m + q p` against `y + j pTx`. -/
@[req "REQ-36213-14.1.1.6-012" "REQ-36213-14.1.1.6-014" "REQ-36213-14.1.1.6-026"
  "REQ-36213-14.1.1.6-028"]
def overlapsReservation (pStep pTx cResel age extra y m p : Nat) : Bool :=
  (List.range cResel).any fun j =>
    (List.range (qCount pStep p age extra)).any fun q => y + j * pTx == m + (q + 1) * p

/-- A candidate with what the UE knows of it: whether an unmonitored subframe hits it, and by
how much the RSRP of each overlapping reservation is above its threshold `Th_{a,b}` (dB). -/
@[req "REQ-36213-14.1.1.6-027"]
structure Candidate where
  resource : Nat × Nat
  unmonitored : Bool
  margins : List Int
  /-- The linear average of S-RSSI, in any unit: only its order matters. -/
  rssi : Nat
deriving DecidableEq, Repr

/-- Excluded with the thresholds raised by `r` dB: hit by an unmonitored subframe, or a
reservation above the raised threshold. -/
@[req "REQ-36213-14.1.1.6-007" "REQ-36213-14.1.1.6-011" "REQ-36213-14.1.1.6-013"
  "REQ-36213-14.1.1.6-025"]
def excluded (r : Int) (c : Candidate) : Bool := c.unmonitored || c.margins.any (r < ·)

/-- The set `S_A` with the thresholds raised by `r` dB. -/
def remaining (r : Int) (l : List Candidate) : List Candidate := l.filter fun c => !excluded r c

/-- `S_A` holds at least `0.2 M_total` candidates. -/
def enough (r : Int) (l : List Candidate) : Bool := decide (l.length ≤ 5 * (remaining r l).length)

/-- Raising the thresholds never removes a candidate from `S_A`. -/
theorem remaining_mono (r r' : Int) (h : r ≤ r') (l : List Candidate) :
    (remaining r l).length ≤ (remaining r' l).length := by
  unfold remaining
  induction l with
  | nil => simp
  | cons c l ih =>
    have hc : (!excluded r c) = true → (!excluded r' c) = true := by
      simp only [excluded, Bool.not_eq_true', Bool.or_eq_false_iff, List.any_eq_false,
        decide_eq_true_iff]
      rintro ⟨h1, h2⟩
      exact ⟨h1, fun x hx => by have := h2 x hx; omega⟩
    simp only [List.filter_cons]
    split <;> split <;> simp_all; omega

/-- When the unmonitored subframes leave less than a fifth of the candidates, no threshold is
high enough: the loop of step 7 does not end. -/
theorem loop_never_ends (l : List Candidate)
    (h : 5 * (l.filter fun c => !c.unmonitored).length < l.length) (r : Int) :
    enough r l = false := by
  have hsplit : remaining r l =
      (l.filter fun c => !c.unmonitored).filter fun c => !c.margins.any (r < ·) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro c _
    simp [excluded, Bool.and_comm]
  have hle : (remaining r l).length ≤ (l.filter fun c => !c.unmonitored).length := by
    rw [hsplit]
    exact List.length_filter_le _ _
  simp only [enough, decide_eq_false_iff_not]
  omega

private theorem le_foldr_max (l : List Int) : ∀ x ∈ l, x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Int.le_max_left _ _
    · exact Int.le_trans (ih x hx) (Int.le_max_right _ _)

/-- Otherwise some number of 3 dB steps is enough. -/
theorem loop_ends (l : List Candidate)
    (h : l.length ≤ 5 * (l.filter fun c => !c.unmonitored).length) :
    ∃ k : Nat, enough (3 * k) l = true := by
  let b := (l.flatMap (·.margins)).foldr max 0
  refine ⟨b.toNat, ?_⟩
  have heq : remaining (3 * (b.toNat : Int)) l = l.filter fun c => !c.unmonitored := by
    unfold remaining
    apply List.filter_congr
    intro c hc
    have hm : c.margins.any (fun m => decide (3 * (b.toNat : Int) < m)) = false := by
      rw [List.any_eq_false]
      intro x hx
      have h1 : x ≤ b := le_foldr_max _ x (List.mem_flatMap.2 ⟨c, hc, hx⟩)
      simp only [decide_eq_true_iff]
      omega
    rw [excluded, hm, Bool.or_false]
  simp only [enough, heq, decide_eq_true_iff]
  exact h

/-- The raise of step 7: the first number of 3 dB steps that leaves enough candidates. -/
def thresholdSteps (l : List Candidate) (h : ∃ k : Nat, enough (3 * k) l = true) : Nat :=
  Nat.find h

/-- It leaves enough, and fewer steps do not. -/
theorem thresholdSteps_spec (l : List Candidate) (h : ∃ k : Nat, enough (3 * k) l = true) :
    enough (3 * thresholdSteps l h) l = true ∧
      ∀ k < thresholdSteps l h, ¬enough (3 * k) l = true :=
  ⟨Nat.find_spec h, fun _ hk => Nat.find_min h hk⟩

/-! ### Ranking and report -/

/-- `⌈0.2 M_total⌉`. -/
def fifth (total : Nat) : Nat := (total + 4) / 5

/-- `S_B`: the candidates of `S_A` moved in order of increasing metric until a fifth of
`M_total`. -/
@[req "REQ-36213-14.1.1.6-016" "REQ-36213-14.1.1.6-017" "REQ-36213-14.1.1.6-036"
  "REQ-36213-14.1.1.6-037"]
def reported (total : Nat) (sa : List Candidate) : List Candidate :=
  (sa.mergeSort fun a b => decide (a.rssi ≤ b.rssi)).take (fifth total)

/-- The report has `⌈0.2 M_total⌉` candidates of `S_A` when `S_A` is large enough. -/
theorem reported_length (total : Nat) (sa : List Candidate) (h : total ≤ 5 * sa.length) :
    (reported total sa).length = fifth total := by
  simp only [reported, List.length_take, List.length_mergeSort, fifth]
  omega

/-- No candidate left in `S_A` has a smaller metric than a reported one. -/
theorem reported_smallest (total : Nat) (sa : List Candidate) :
    ∀ x ∈ reported total sa,
      ∀ y ∈ (sa.mergeSort fun a b => decide (a.rssi ≤ b.rssi)).drop (fifth total),
        x.rssi ≤ y.rssi := by
  have hsorted : (sa.mergeSort fun a b => decide (a.rssi ≤ b.rssi)).Pairwise
      (fun a b => decide (a.rssi ≤ b.rssi) = true) := by
    apply List.pairwise_mergeSort
    · intro a b c h1 h2
      simp only [decide_eq_true_iff] at h1 h2 ⊢
      omega
    · intro a b
      simp only [Bool.or_eq_true, decide_eq_true_iff]
      omega
  rw [← List.take_append_drop (fifth total) (sa.mergeSort _), List.pairwise_append] at hsorted
  intro x hx y hy
  have := hsorted.2.2 x hx y hy
  simpa using this

/-- Candidates on a carrier the UE cannot transmit on together with the resources already
selected on other carriers are removed from the report. -/
@[req "REQ-36213-14.1.1.6-018" "REQ-36213-14.1.1.6-030" "REQ-36213-14.1.1.6-034"]
def multiCarrierFilter (supported : Nat × Nat → Bool) (sb : List Candidate) : List Candidate :=
  sb.filter fun c => supported c.resource

/-- The set reported to higher layers, in mode 4 for transmission and in mode 3 as a sensing
measurement: the thresholds raised as needed, then the ranking and the multi-carrier filter. -/
@[req "REQ-36213-14.1.1.6-002" "REQ-36213-14.1.1.6-019" "REQ-36213-14.1.1.6-031"
  "REQ-36213-14.1.1.6-035"]
def sensingReport (l : List Candidate) (h : ∃ k : Nat, enough (3 * k) l = true)
    (supported : Nat × Nat → Bool) : List Candidate :=
  multiCarrierFilter supported (reported l.length (remaining (3 * thresholdSteps l h) l))

/-- Every reported resource is a candidate that was monitored. -/
theorem sensingReport_monitored (l : List Candidate) (h : ∃ k : Nat, enough (3 * k) l = true)
    (s : Nat × Nat → Bool) : ∀ c ∈ sensingReport l h s, c ∈ l ∧ c.unmonitored = false := by
  intro c hc
  simp only [sensingReport, multiCarrierFilter, List.mem_filter] at hc
  have h1 := List.mem_of_mem_take hc.1
  rw [List.mem_mergeSort] at h1
  simp only [remaining, List.mem_filter, excluded, Bool.not_eq_true', Bool.or_eq_false_iff] at h1
  exact ⟨h1.1, h1.2.1⟩

end FiveGLean.TS36213.Sl
