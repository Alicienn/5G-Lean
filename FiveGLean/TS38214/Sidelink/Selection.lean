/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38214.Sidelink.Alloc

/-!
# TS 38.214 clause 8.1.4: resource selection in sidelink mode 2

An executable model of the procedure by which a UE picks the candidate
resources it reports to higher layers:

1. the candidate single-slot or multi-slot resources of the selection window;
2. the monitored slots of the sensing window and the SCI received there;
3. the RSRP thresholds `Th(p_i, p_j)`;
4. to 6. `S_A` is initialised, then the resources of unmonitored slots and the
   resources reserved by strong SCI are excluded;
7. while fewer than `X · M_total` resources remain, every threshold is raised by
   3 dB.

Main theorems: the loop of step 7 terminates with at least `X · M_total`
resources (`selectResources_enough`), the reported resources are candidates
(`selectResources_subset`), and, with a threshold offset large enough for every
received SCI, step 6 excludes nothing (`step6_of_weak`).

Slots are logical slot indices `t'_y` of the resource pool. RSRP values and
thresholds are integers in dBm.
-/

namespace FiveGLean.TS38214.Sidelink

/-! ### Parameters provided by higher layers -/

/-- `sl-PreemptionEnable`: absent, `enabled`, or a priority `prio_pre`. -/
@[req "REQ-38214-8.2.4.2-016"]
inductive Preemption where
  | notProvided
  | enabled
  | priority (prioPre : Nat)
  deriving DecidableEq, Repr

/-- The parameters of one invocation of the selection procedure. -/
@[req "REQ-38214-8.1.4-005" "REQ-38214-8.1.4-010" "REQ-38214-8.1.4-011"]
structure SelectionRequest where
  /-- L1 priority `prio_TX` (1 to 8; a lower value is a higher priority). -/
  prioTx : Nat
  /-- Remaining packet delay budget in slots. -/
  delayBudget : Nat
  /-- Number of sub-channels `L_subCH`. -/
  lSubch : Nat
  /-- Number of RB sets `L_RBset` (1 without `interlaceRB`). -/
  lRbSet : Nat := 1
  /-- `N_slot,MCSt`, consecutive slots of multi-slot transmission. -/
  nSlotMcst : Option Nat := none
  /-- `P_rsvp_TX` in ms; 0 or absent means aperiodic. -/
  periodMs : Nat := 0
  deriving Repr

/-- Configuration of the resource pool used by the procedure. -/
structure SelectionPool where
  nSubch : Nat
  nRbSet : Nat := 1
  /-- `sl-ResourceReservePeriodList`, in ms. -/
  periodList : List Nat
  /-- `T'_max` (clause 8.1.7). -/
  tMax : Nat
  /-- `μ_SL`. -/
  mu : Fin 4
  /-- `sl-SelectionWindowList`: `T_2min` per priority, in slots. -/
  t2minList : List Nat
  /-- `sl-Thres-RSRP-List`: 64 thresholds in dBm. -/
  thresholds : List Int
  /-- `sl-TxPercentageList` per priority, in percent. -/
  txPercentList : List Nat
  preemption : Preemption := .notProvided
  /-- `sl-SensingWindow` in ms. -/
  sensingWindowMs : Nat
  deriving Repr

/-- `T_2min` for the priority of the transmission. -/
@[req "REQ-38214-8.1.4-018"]
def t2min (p : SelectionPool) (prioTx : Nat) : Nat := p.t2minList.getD (prioTx - 1) 0

/-- `X`: the percentage of `sl-TxPercentageList` for the priority. -/
@[req "REQ-38214-8.1.4-023"]
def txPercent (p : SelectionPool) (prioTx : Nat) : Nat := p.txPercentList.getD (prioTx - 1) 20

/-- `T_0`, the number of slots corresponding to `sl-SensingWindow` ms. -/
@[req "REQ-38214-8.1.4-022"]
def t0Slots (p : SelectionPool) : Nat := p.sensingWindowMs * 2 ^ p.mu.val

/-- Table 8.1.4-1: `T_proc,0^SL` in slots. -/
@[req "REQ-38214-8.1.4-137" "REQ-38214-8.1.4-138" "REQ-38214-8.1.4-139" "REQ-38214-8.1.4-140"]
def tProc0 : Fin 4 → Nat
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 4

/-- Table 8.1.4-2: `T_proc,1^SL` in slots. -/
@[req "REQ-38214-8.1.4-146" "REQ-38214-8.1.4-147" "REQ-38214-8.1.4-148" "REQ-38214-8.1.4-149"]
def tProc1 : Fin 4 → Nat
  | 0 => 3
  | 1 => 5
  | 2 => 9
  | 3 => 17

/-! ### Selection window and candidate resources (step 1) -/

/-- `0 ≤ T_1 ≤ T_proc,1`, chosen by the UE. -/
@[req "REQ-38214-8.1.4-054"]
def t1Valid (mu : Fin 4) (t1 : Nat) : Bool := decide (t1 ≤ tProc1 mu)

/-- `T_2`: any value from `T_2min` to the remaining delay budget if `T_2min` is
shorter, else the remaining delay budget. -/
@[req "REQ-38214-8.1.4-055"]
def t2Valid (tmin budget t2 : Nat) : Bool :=
  if tmin < budget then decide (tmin ≤ t2 ∧ t2 ≤ budget) else t2 == budget

/-- A candidate resource `R_x,y,z`: sub-channels from `x`, slot `y`, RB sets from
`z`. -/
structure Candidate where
  x : Nat
  y : Nat
  z : Nat := 0
  deriving DecidableEq, Repr

/-- Number of slots of a candidate: `N_slot,MCSt` when larger than 1, else one
slot (multi-slot or single-slot candidate definition). -/
@[req "REQ-38214-8.1.4-046" "REQ-38214-8.1.4-047" "REQ-38214-8.1.4-014"]
def candidateSlotCount (nSlotMcst : Option Nat) : Nat :=
  match nSlotMcst with
  | some n => if 1 < n then n else 1
  | none => 1

/-- Candidate single-slot or multi-slot resources: `L_subCH` contiguous
sub-channels starting at `x` in slot `y` (and `L_RBset` contiguous RB sets
starting at `z`); any set of such resources of the pool in the window is a
candidate. `slots` are the candidate slots `y` of the window `[n + T_1,
n + T_2]`. -/
@[req "REQ-38214-8.1.4-050" "REQ-38214-8.1.4-051" "REQ-38214-8.1.4-052"]
def candidates (pool : SelectionPool) (r : SelectionRequest) (slots : List Nat) :
    List Candidate :=
  slots.flatMap fun y =>
    (List.range (pool.nSubch + 1 - r.lSubch)).flatMap fun x =>
      (List.range (pool.nRbSet + 1 - r.lRbSet)).map fun z => ⟨x, y, z⟩

/-- A multi-slot candidate needs `N` slots of the pool that are consecutive in
physical slots (`physical` gives the physical slot of a logical slot). -/
@[req "REQ-38214-8.1.4-048" "REQ-38214-8.1.4-049"]
def multiSlotStartOk (physical : Nat → Nat) (n y : Nat) : Bool :=
  (List.range n).all fun k => physical (y + k) == physical y + k

/-- The window of logical slots `[n + T_1, n + T_2]`. -/
def windowSlots (n t1 t2 : Nat) : List Nat := (List.range (t2 + 1 - t1)).map fun k => n + t1 + k

/-- A candidate lies within the sub-channels and RB sets of the pool. -/
theorem candidates_fit (pool : SelectionPool) (r : SelectionRequest) (slots : List Nat)
    (c : Candidate) (h : c ∈ candidates pool r slots) :
    c.y ∈ slots ∧ c.x + r.lSubch ≤ pool.nSubch ∧ c.z + r.lRbSet ≤ pool.nRbSet := by
  simp only [candidates, List.mem_flatMap, List.mem_map, List.mem_range] at h
  obtain ⟨y, hy, x, hx, z, hz, rfl⟩ := h
  exact ⟨hy, by simp only []; omega, by simp only []; omega⟩

/-- Exclusions of step 1 for the contiguous structure: candidates whose lowest
sub-channel has intra-cell guard band PRBs, and, if reported, candidates using an
RB set with consistent LBT failure. -/
@[req "REQ-38214-8.1.4-060" "REQ-38214-8.1.4-061"]
def step1Filter (guardSubch : Nat → Bool) (failedRbSets : List Nat) (lRbSet : Nat)
    (cs : List Candidate) : List Candidate :=
  cs.filter fun c => !guardSubch c.x &&
    !(List.range lRbSet).any fun k => failedRbSets.contains (c.z + k)

/-- `M_total` is the number of candidates remaining after step 1. -/
@[req "REQ-38214-8.1.4-062"]
def mTotal (cs : List Candidate) : Nat := cs.length

/-! ### Sensing (step 2) -/

/-- The sensing window `[n − T_0, n − T_proc,0)` of full sensing. -/
@[req "REQ-38214-8.1.4-063"]
def inSensingWindow (n t0 proc0 m : Nat) : Bool := decide (n ≤ m + t0 ∧ m + proc0 < n)

/-- The UE monitors the pool slots of the sensing window except those in which its
own transmissions occur. -/
@[req "REQ-38214-8.1.4-064"]
def monitored (n t0 proc0 : Nat) (ownTx : List Nat) (m : Nat) : Bool :=
  inSensingWindow n t0 proc0 m && !ownTx.contains m

/-- An SCI format 1-A received in slot `slot`, with its measured RSRP. -/
structure ReceivedSci where
  slot : Nat
  prio : Nat
  rsrp : Int
  /-- `Resource reservation period` in ms, if the field is present. -/
  periodMs : Option Nat
  lSubch : Nat
  lRbSet : Nat := 1
  /-- Resources indicated according to clause 8.1.5. -/
  resources : List IndicatedResource
  deriving Repr

/-- The behaviour of the following steps is based on the SCI decoded and the
RSRP measured in monitored slots. -/
@[req "REQ-38214-8.1.4-065"]
def sensedSci (mon : Nat → Bool) (rx : List ReceivedSci) : List ReceivedSci :=
  rx.filter fun s => mon s.slot

/-! ### Thresholds (step 3) -/

/-- `Th(p_i, p_j)`: the value of the `i`-th field of `sl-Thres-RSRP-List`, with
`i = p_i + (p_j − 1) · 8` (counting from 1). -/
@[req "REQ-38214-8.1.4-019" "REQ-38214-8.1.4-085" "REQ-38331-6.3.5-012"
  "REQ-38331-6.3.5-027"]
def thresholdOf (list : List Int) (pi pj : Nat) : Int := list.getD (pi + (pj - 1) * 8 - 1) 0

/-! ### Exclusion by reservations (steps 5 and 6) -/

/-- `Q`: the number of periods of a received reservation that reach into the
selection window. `tscal` and `prx` are in ms; `n' − m` and `P'_rsvp_RX` in
logical slots. -/
@[req "REQ-38214-8.1.4-112"]
def reservationQ (tscal prx nPrime m prxSlots : Nat) : Nat :=
  if prx < tscal ∧ nPrime - m ≤ prxSlots then (tscal + prx - 1) / prx else 1

/-- `T_scal` with full sensing: the selection window size `T_2` in ms. -/
def tScalFull (mu : Fin 4) (t2 : Nat) : Nat := (t2 + 2 ^ mu.val - 1) / 2 ^ mu.val

/-- `T_scal` with partial sensing: `t'_yL − (t'_yi − T_proc,1)` in ms, where
`yL` is the last and `yi` the first of the candidate slots. -/
@[req "REQ-38214-8.1.4-113" "REQ-38214-8.1.4-114"]
def tScalPartial (mu : Fin 4) (yFirst yLast : Nat) : Nat :=
  (yLast + tProc1 mu - yFirst + 2 ^ mu.val - 1) / 2 ^ mu.val

/-- Context of the exclusion steps. -/
structure SelectionContext where
  pool : SelectionPool
  request : SelectionRequest
  /-- `n'`: the first pool slot not before slot `n`. -/
  nPrime : Nat
  /-- `T_scal` in ms. -/
  tScal : Nat
  /-- `C_resel` (clause 8.1.5). -/
  cresel : Nat
  deriving Repr

/-- `P'_rsvp_TX`: the transmission period in logical slots (clause 8.1.7). -/
@[req "REQ-38214-8.1.4-038"]
def SelectionContext.txPeriodSlots (c : SelectionContext) : Nat :=
  periodInLogicalSlots c.pool.tMax c.request.periodMs

/-- The slots used by a received SCI: the slots it indicates, and, if and only if
the reservation period field is present, the same resources `q · P'_rsvp_RX`
later, `q = 1 … Q`. -/
def reservedSlots (c : SelectionContext) (s : ReceivedSci) :
    List (Nat × IndicatedResource) :=
  let qs : List Nat :=
    match s.periodMs with
    | some prx =>
      let prxSlots := periodInLogicalSlots c.pool.tMax prx
      (List.range (reservationQ c.tScal prx c.nPrime s.slot prxSlots + 1)).map
        fun q => q * prxSlots
    | none => [0]
  qs.flatMap fun d => s.resources.map fun r => (s.slot + d + r.offset, r)

/-- Two intervals `[a, a + la)` and `[b, b + lb)` intersect. -/
def overlaps (a la b lb : Nat) : Bool := decide (a < b + lb ∧ b < a + la)

/-- Condition c of step 6: the resources of the SCI overlap the candidate
`R_x,y+j·P'rsvp_TX`, `j = 0 … C_resel − 1`, in slot, sub-channels and RB sets. -/
def conflicts (c : SelectionContext) (cand : Candidate) (s : ReceivedSci) : Bool :=
  (reservedSlots c s).any fun sr =>
    (List.range c.cresel).any fun j =>
      (List.range (candidateSlotCount c.request.nSlotMcst)).any fun k =>
        sr.1 == cand.y + j * c.txPeriodSlots + k &&
          overlaps cand.x c.request.lSubch sr.2.startSubch s.lSubch &&
          overlaps cand.z c.request.lRbSet sr.2.startRbSet s.lRbSet

/-- Condition b of step 6: the RSRP is higher than the threshold, raised by
`offset` dB. -/
@[req "REQ-38214-8.1.4-110"]
def strong (c : SelectionContext) (offset : Int) (s : ReceivedSci) : Bool :=
  decide (thresholdOf c.pool.thresholds s.prio c.request.prioTx + offset < s.rsrp)

/-- Step 6 exclusion of one candidate: some received SCI, with its reservation
period and priority, is strong and conflicts with it. -/
@[req "REQ-38214-8.1.4-108" "REQ-38214-8.1.4-109" "REQ-38214-8.1.4-111"]
def excluded6 (c : SelectionContext) (offset : Int) (scis : List ReceivedSci)
    (cand : Candidate) : Bool :=
  scis.any fun s => strong c offset s && conflicts c cand s

/-- The hypothetical SCI of step 5: received in slot `m`, with reservation period
`p`, indicating all sub-channels (and RB sets) of the pool in that slot. -/
def hypotheticalSci (pool : SelectionPool) (m p : Nat) : ReceivedSci :=
  { slot := m, prio := 1, rsrp := 0, periodMs := some p, lSubch := pool.nSubch,
    lRbSet := pool.nRbSet, resources := [⟨0, 0, 0⟩] }

/-- Step 5 exclusion: a candidate is excluded if for some slot `m` that was not
monitored and for some period of `sl-ResourceReservePeriodList`, the
hypothetical SCI would conflict with it. -/
@[req "REQ-38214-8.1.4-091" "REQ-38214-8.1.4-092" "REQ-38214-8.1.4-093"]
def excluded5 (c : SelectionContext) (unmonitored : List Nat) (cand : Candidate) : Bool :=
  unmonitored.any fun m =>
    c.pool.periodList.any fun p => conflicts c cand (hypotheticalSci c.pool m p)

/-- Whether `S_A` holds at least `X · M_total` resources (`X` in percent). -/
def enoughResources (xPercent mtot : Nat) (sa : List Candidate) : Bool :=
  decide (xPercent * mtot ≤ 100 * sa.length)

/-- Steps 4, 5 and 5a: `S_A` starts with all candidates of step 1; the step 5
exclusion is undone if it leaves fewer than `X · M_total` resources. -/
@[req "REQ-38214-8.1.4-090" "REQ-38214-8.1.4-107"]
def step45 (xPercent : Nat) (ex5 : Candidate → Bool) (all : List Candidate) :
    List Candidate :=
  let sa := all.filter fun cand => !ex5 cand
  if enoughResources xPercent all.length sa then sa else all

/-- Step 6 applied to `S_A`. -/
def step6 (c : SelectionContext) (offset : Int) (scis : List ReceivedSci)
    (sa : List Candidate) : List Candidate :=
  sa.filter fun cand => !excluded6 c offset scis cand

/-- Step 7: raise every threshold by 3 dB and continue from step 4 while fewer
than `X · M_total` resources remain (`fuel` bounds the number of raises).
Returns `S_A` and the total raise in dB. -/
@[req "REQ-38214-8.1.4-122"]
def raiseLoop (c : SelectionContext) (xPercent : Nat) (ex5 : Candidate → Bool)
    (scis : List ReceivedSci) (all : List Candidate) :
    Nat → Int → List Candidate × Int
  | 0, offset => (step6 c offset scis (step45 xPercent ex5 all), offset)
  | fuel + 1, offset =>
    let sa := step6 c offset scis (step45 xPercent ex5 all)
    if enoughResources xPercent all.length sa then (sa, offset)
    else raiseLoop c xPercent ex5 scis all fuel (offset + 3)

/-- A number of 3 dB raises after which no received SCI is strong. -/
def raiseBound (c : SelectionContext) (scis : List ReceivedSci) : Nat :=
  scis.foldl
    (fun a s => max a (s.rsrp - thresholdOf c.pool.thresholds s.prio c.request.prioTx).toNat) 0

/-- Steps 4 to 7: the set `S_A` reported to higher layers, with the final raise of
the thresholds. -/
@[req "REQ-38214-8.1.4-045" "REQ-38214-8.1.4-124"]
def selectWith (c : SelectionContext) (xPercent : Nat) (ex5 : Candidate → Bool)
    (scis : List ReceivedSci) (all : List Candidate) : List Candidate × Int :=
  raiseLoop c xPercent ex5 scis all (raiseBound c scis) 0

/-- The procedure with the step 5 exclusion of data resources. -/
def selectResources (c : SelectionContext) (xPercent : Nat) (unmonitored : List Nat)
    (scis : List ReceivedSci) (all : List Candidate) : List Candidate × Int :=
  selectWith c xPercent (excluded5 c unmonitored) scis all

/-! ### Properties of the procedure -/

theorem foldl_max_le (f : ReceivedSci → Nat) (l : List ReceivedSci) (a : Nat) :
    a ≤ l.foldl (fun b s => max b (f s)) a := by
  induction l generalizing a with
  | nil => exact Nat.le_refl _
  | cons h t ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

theorem le_foldl_max (f : ReceivedSci → Nat) (l : List ReceivedSci) (a : Nat) (s : ReceivedSci)
    (hs : s ∈ l) : f s ≤ l.foldl (fun b s => max b (f s)) a := by
  induction l generalizing a with
  | nil => cases hs
  | cons h t ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hs with rfl | ht
    · exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_le _ _ _)
    · exact ih _ ht

/-- With a raise at least as large as `rsrp − Th` for every received SCI, step 6
excludes nothing. -/
theorem step6_of_weak (c : SelectionContext) (offset : Int) (scis : List ReceivedSci)
    (sa : List Candidate)
    (h : ∀ s ∈ scis, s.rsrp ≤ thresholdOf c.pool.thresholds s.prio c.request.prioTx + offset) :
    step6 c offset scis sa = sa := by
  unfold step6
  rw [List.filter_eq_self]
  intro cand _
  simp only [Bool.not_eq_true', excluded6, List.any_eq_false, Bool.and_eq_true, not_and]
  intro s hs hstrong
  have := h s hs
  simp only [strong, decide_eq_true_eq] at hstrong
  omega

theorem step45_enough (x : Nat) (ex5 : Candidate → Bool) (all : List Candidate)
    (hx : x ≤ 100) : enoughResources x all.length (step45 x ex5 all) = true := by
  unfold step45
  simp only []
  split
  · assumption
  · simp only [enoughResources, decide_eq_true_eq]
    exact Nat.mul_le_mul_right _ hx

theorem raiseLoop_enough (c : SelectionContext) (x : Nat) (ex5 : Candidate → Bool)
    (scis : List ReceivedSci) (all : List Candidate) (hx : x ≤ 100) (fuel : Nat) :
    ∀ offset : Int,
      (∀ s ∈ scis, s.rsrp ≤ thresholdOf c.pool.thresholds s.prio c.request.prioTx +
        (offset + 3 * fuel)) →
      enoughResources x all.length (raiseLoop c x ex5 scis all fuel offset).1 = true := by
  induction fuel with
  | zero =>
    intro offset h
    simp only [raiseLoop]
    rw [step6_of_weak c offset scis _ (by simpa using h)]
    exact step45_enough x ex5 all hx
  | succ n ih =>
    intro offset h
    simp only [raiseLoop]
    split
    · assumption
    · apply ih
      intro s hs
      have := h s hs
      omega

theorem selectWith_enough (c : SelectionContext) (x : Nat) (ex5 : Candidate → Bool)
    (scis : List ReceivedSci) (all : List Candidate) (hx : x ≤ 100) :
    enoughResources x all.length (selectWith c x ex5 scis all).1 = true := by
  apply raiseLoop_enough c x ex5 scis all hx
  intro s hs
  have h := le_foldl_max
    (fun s => (s.rsrp - thresholdOf c.pool.thresholds s.prio c.request.prioTx).toNat)
    scis 0 s hs
  unfold raiseBound
  omega

/-- Step 7 terminates with at least `X · M_total` resources in `S_A`. -/
@[req "REQ-38214-8.1.4-122"]
theorem selectResources_enough (c : SelectionContext) (x : Nat) (um : List Nat)
    (scis : List ReceivedSci) (all : List Candidate) (hx : x ≤ 100) :
    enoughResources x all.length (selectResources c x um scis all).1 = true :=
  selectWith_enough c x _ scis all hx

theorem step45_subset (x : Nat) (ex5 : Candidate → Bool) (all : List Candidate) :
    ∀ y ∈ step45 x ex5 all, y ∈ all := by
  intro y hy
  unfold step45 at hy
  simp only [] at hy
  split at hy
  · exact (List.mem_filter.mp hy).1
  · exact hy

theorem raiseLoop_subset (c : SelectionContext) (x : Nat) (ex5 : Candidate → Bool)
    (scis : List ReceivedSci) (all : List Candidate) (fuel : Nat) :
    ∀ offset : Int, ∀ y ∈ (raiseLoop c x ex5 scis all fuel offset).1, y ∈ all := by
  induction fuel with
  | zero =>
    intro offset y hy
    simp only [raiseLoop, step6] at hy
    exact step45_subset x ex5 all y ((List.mem_filter.mp hy).1)
  | succ n ih =>
    intro offset y hy
    simp only [raiseLoop] at hy
    split at hy
    · simp only [step6] at hy
      exact step45_subset x ex5 all y ((List.mem_filter.mp hy).1)
    · exact ih _ y hy

theorem selectWith_subset (c : SelectionContext) (x : Nat) (ex5 : Candidate → Bool)
    (scis : List ReceivedSci) (all : List Candidate) :
    ∀ y ∈ (selectWith c x ex5 scis all).1, y ∈ all :=
  raiseLoop_subset c x ex5 scis all _ 0

/-- Every reported resource is a candidate of step 1. -/
@[req "REQ-38214-8.1.4-090"]
theorem selectResources_subset (c : SelectionContext) (x : Nat) (um : List Nat)
    (scis : List ReceivedSci) (all : List Candidate) :
    ∀ y ∈ (selectResources c x um scis all).1, y ∈ all :=
  selectWith_subset c x _ scis all

/-! ### After step 7 -/

/-- Step 7a: with a DRX active time of the receiver and no resource of `S_A` in
it, the UE also includes a candidate within the active time. -/
@[req "REQ-38214-8.1.4-123"]
def addDrxResource (active : Nat → Bool) (all sa : List Candidate) : List Candidate :=
  if sa.any fun r => active r.y then sa
  else match all.find? fun (r : Candidate) => active r.y with
    | some r => r :: sa
    | none => sa

/-- After step 7a there is a resource in the active time whenever some candidate
is in it. -/
theorem addDrxResource_active (active : Nat → Bool) (all sa : List Candidate)
    (h : ∃ r ∈ all, active r.y = true) :
    ∃ r ∈ addDrxResource active all sa, active r.y = true := by
  unfold addDrxResource
  split
  next hany => simpa [List.any_eq_true] using hany
  next =>
    split
    next r hr => exact ⟨r, List.mem_cons_self, by simpa using List.find?_some hr⟩
    next hnone =>
      obtain ⟨r, hr, ha⟩ := h
      exact absurd ha (by simpa using List.find?_eq_none.mp hnone r hr)

/-- Re-evaluation: a resource `r_i` not in `S_A` is reported for re-evaluation. -/
@[req "REQ-38214-8.1.4-125"]
def reevaluation (sa resources : List Candidate) : List Candidate :=
  resources.filter fun r => !sa.contains r

/-- The priority condition of pre-emption. -/
@[req "REQ-38214-8.1.4-129" "REQ-38214-8.1.4-130" "REQ-38214-8.1.4-131" "REQ-38214-8.1.4-024"]
def preemptionPriority (p : Preemption) (prioTx prioRx : Nat) : Bool :=
  match p with
  | .notProvided => false
  | .enabled => decide (prioRx < prioTx)
  | .priority pre => decide (prioRx < pre ∧ prioRx < prioTx)

/-- Pre-emption: `r'_i` is not in `S_A`, a received SCI excludes it in step 6 at
the final threshold, and that SCI satisfies the priority condition. -/
@[req "REQ-38214-8.1.4-126" "REQ-38214-8.1.4-127" "REQ-38214-8.1.4-128"]
def preempted (c : SelectionContext) (finalRaise : Int) (scis : List ReceivedSci)
    (sa : List Candidate) (r : Candidate) : Bool :=
  !sa.contains r && scis.any fun s =>
    strong c finalRaise s && conflicts c r s &&
      preemptionPriority c.pool.preemption c.request.prioTx s.prio

/-- Without `sl-PreemptionEnable` nothing is pre-empted. -/
theorem preempted_notProvided (c : SelectionContext) (o : Int) (scis : List ReceivedSci)
    (sa : List Candidate) (r : Candidate) (h : c.pool.preemption = .notProvided) :
    preempted c o scis sa r = false := by
  simp [preempted, h, preemptionPriority]

/-- A pre-empted resource is excluded by step 6 at the final threshold. -/
theorem preempted_excluded (c : SelectionContext) (o : Int) (scis : List ReceivedSci)
    (sa : List Candidate) (r : Candidate) (h : preempted c o scis sa r = true) :
    excluded6 c o scis r = true := by
  simp only [preempted, Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨_, s, hs, ⟨hstrong, hconf⟩, _⟩ := h
  simp only [excluded6, List.any_eq_true, Bool.and_eq_true]
  exact ⟨s, hs, hstrong, hconf⟩

/-- The slot before which (or after which) the UE determines the resources for
re-evaluation or pre-emption: `r''_i − T_3` with `T_3 = T_proc,1` and `r''_i` the
earliest of the two sets. -/
@[req "REQ-38214-8.1.4-012" "REQ-38214-8.1.4-013" "REQ-38214-8.2.4.2-009"]
def reevaluationSlot (mu : Fin 4) (resources : List Candidate) : Option Nat :=
  (resources.map Candidate.y).min?.map (· - tProc1 mu)

/-! ### Checks -/

private def pool : SelectionPool :=
  { nSubch := 3, periodList := [20], tMax := 10240, mu := 0, t2minList := [],
    thresholds := List.replicate 64 (-100), txPercentList := [], sensingWindowMs := 100 }

private def request : SelectionRequest := { prioTx := 1, delayBudget := 10, lSubch := 1 }

private def ctx : SelectionContext :=
  { pool, request, nPrime := 100, tScal := 10, cresel := 1 }

private def cands : List Candidate := candidates pool request (windowSlots 100 1 4)

/-- A strong SCI that reserves every sub-channel of slot 101 and 102 through its
periodic repetition. -/
private def rx : ReceivedSci :=
  { slot := 81, prio := 2, rsrp := -90, periodMs := some 20, lSubch := 3,
    resources := [⟨0, 0, 0⟩, ⟨1, 0, 0⟩] }

#guard cands.length = 12
#guard (selectResources ctx 20 [] [rx] cands).1.length = 6
#guard (selectResources ctx 20 [] [rx] cands).2 = 0
#guard (selectResources ctx 75 [] [rx] cands).1.length = 12
#guard (selectResources ctx 75 [] [rx] cands).2 = 12
#guard (selectResources ctx 20 [81] [] cands).1.length = 9
#guard reevaluation (selectResources ctx 20 [] [rx] cands).1 [⟨0, 101, 0⟩] = [⟨0, 101, 0⟩]

end FiveGLean.TS38214.Sidelink
