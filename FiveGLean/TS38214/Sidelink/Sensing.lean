/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38214.Sidelink.Selection

/-!
# TS 38.214 clause 8.1.4: sensing modes, partial sensing and LTE coexistence

Which sensing mode applies, the periodic-based and contiguous partial sensing
occasions, the re-evaluation and pre-emption checks of partial sensing, and the
exclusion steps used when the pool is shared with LTE sidelink. The procedure
itself is in `Selection.lean`.
-/

namespace FiveGLean.TS38214.Sidelink

/-! ### Triggering and sensing modes -/

/-- The request of higher layers in slot `n` to report a subset of resources. -/
@[req "REQ-38214-8.1.4-015" "REQ-38214-8.1.4-016"]
structure SelectionTrigger where
  slot : Nat
  poolId : Nat
  request : SelectionRequest
  /-- Re-evaluation set `(r_0, …)`. -/
  reevaluationSet : List Candidate := []
  /-- Pre-emption set `(r'_0, …)`. -/
  preemptionSet : List Candidate := []
  /-- Resource selection mechanism indicated by higher layers. -/
  mechanism : Option Nat := none
  /-- `rbSetsWithConsecutiveLBTFailure`. -/
  lbtFailedRbSets : List Nat := []
  deriving Repr

/-- In mode 2 the higher layer can request the UE to determine the resources of a
carrier: the request carries the pool, `prio_TX`, the delay budget, `L_subCH`
(and `L_RBset`), and optionally `N_slot,MCSt` and `P_rsvp_TX`. -/
@[req "REQ-38214-8.1.4-001" "REQ-38214-8.1.4-002" "REQ-38214-8.1.4-003" "REQ-38214-8.1.4-004"]
def mode2Trigger (slot poolId prio budget lSubch : Nat) (lRbSet : Nat := 1)
    (nSlot : Option Nat := none) (period : Nat := 0) : SelectionTrigger :=
  { slot, poolId,
    request := { prioTx := prio, delayBudget := budget, lSubch, lRbSet,
                 nSlotMcst := nSlot, periodMs := period } }

/-- The optional parameters and the number of sub-channels of the request:
`L_subCH` in each RB set, `L_RBset` RB sets with `interlaceRB`. -/
@[req "REQ-38214-8.1.4-006"]
def requestSize (s : TxStructure) (r : SelectionRequest) : Nat × Nat :=
  match s with
  | .contiguousRB => (r.lSubch, 1)
  | .interlaceRB => (r.lSubch, r.lRbSet)

/-- With `contiguousRB`, `L_subCH` counts the sub-channels of all used RB sets;
with `interlaceRB`, the sub-channels in each of the `L_RBset` RB sets. -/
@[req "REQ-38214-8.1.4-007" "REQ-38214-8.1.4-008" "REQ-38214-8.1.4-009"]
theorem requestSize_structures (r : SelectionRequest) :
    requestSize .contiguousRB r = (r.lSubch, 1) ∧
      requestSize .interlaceRB r = (r.lSubch, r.lRbSet) := ⟨rfl, rfl⟩

/-- Sensing procedures. -/
inductive SensingMode where
  | full
  | periodicPartial
  | contiguousPartial
  deriving DecidableEq, Repr

/-- Configuration that selects the sensing procedures. -/
structure SensingConfig where
  /-- `sl-AllowedResourceSelectionConfig` includes full / partial sensing. -/
  allowFull : Bool
  allowPartial : Bool
  /-- Higher layers configure full / partial sensing in the UE. -/
  ueFull : Bool
  uePartial : Bool
  /-- `sl-MultiReserveResource` enabled (periodic reservations). -/
  multiReserve : Bool
  deriving DecidableEq, Repr

/-- The sensing procedures the UE performs: full sensing when allowed and
configured; else periodic-based partial sensing when periodic reservations are
enabled, and contiguous partial sensing, when partial sensing is allowed and
configured. -/
@[req "REQ-38214-8.1.4-039" "REQ-38214-8.1.4-040" "REQ-38214-8.1.4-041"]
def sensingModes (c : SensingConfig) : List SensingMode :=
  if c.allowFull && c.ueFull then [.full]
  else if c.allowPartial && c.uePartial then
    (if c.multiReserve then [.periodicPartial] else []) ++ [.contiguousPartial]
  else []

/-- Periodic-based partial sensing needs periodic reservations. -/
theorem periodic_needs_multiReserve (c : SensingConfig)
    (h : SensingMode.periodicPartial ∈ sensingModes c) : c.multiReserve = true := by
  unfold sensingModes at h
  split at h
  · simp at h
  · split at h
    · cases hm : c.multiReserve
      · simp [hm] at h
      · rfl
    · simp at h

/-! ### Candidate slots of partial sensing -/

/-- With partial sensing the UE selects `Y ≥ Y_min` candidate slots (periodic
transmission) or `Y' ≥ Y'_min` (aperiodic transmission) among the window; if
`Y'` is smaller than `Y'_min`, other slots may be added. -/
@[req "REQ-38214-8.1.4-056" "REQ-38214-8.1.4-057" "REQ-38214-8.1.4-058" "REQ-38214-8.1.4-059"]
def partialSlotsValid (periodic implementationAdds : Bool) (yMin yPrimeMin : Nat)
    (chosen : List Nat) : Bool :=
  if periodic then decide (yMin ≤ chosen.length)
  else decide (yPrimeMin ≤ chosen.length) || implementationAdds

/-- `Y_min` is `sl-MinNumCandidateSlotsPeriodic`, `Y'_min` is
`sl-MinNumCandidateSlotsAperiodic`; they concern periodic and aperiodic
transmissions. -/
@[req "REQ-38214-8.1.4-025" "REQ-38214-8.1.4-026"]
def minCandidateSlots (periodMs yMin yPrimeMin : Nat) : Nat :=
  if periodMs ≠ 0 then yMin else yPrimeMin

/-- Candidates of partial sensing are the resources of the selected `Y` (or `Y'`)
slots only. -/
@[req "REQ-38214-8.1.4-053"]
def partialCandidates (pool : SelectionPool) (r : SelectionRequest) (window selected : List Nat) :
    List Candidate :=
  candidates pool r (selected.filter window.contains)

theorem partialCandidates_in_window (pool : SelectionPool) (r : SelectionRequest)
    (w s : List Nat) (c : Candidate) (h : c ∈ partialCandidates pool r w s) :
    c.y ∈ w ∧ c.y ∈ s := by
  have := (candidates_fit pool r _ c h).1
  simp only [List.mem_filter, List.contains_iff_mem] at this
  exact ⟨this.2, this.1⟩

/-! ### Periodic-based partial sensing -/

/-- `P_reserve`: the periods of `sl-PBPS-OccasionReservePeriodList` if
configured, else all periods of `sl-ResourceReservePeriodList`. -/
@[req "REQ-38214-8.1.4-027" "REQ-38214-8.1.4-028" "REQ-38214-8.1.4-068"]
def pbpsPeriods (occasionList : Option (List Nat)) (reserveList : List Nat) : List Nat :=
  occasionList.getD reserveList

/-- The smallest `k ≥ 1` such that the occasion `y − k · P'` is earlier than
`y0 − margin`, written `y + margin < y0 + k · P'`; `margin` is
`T_proc,0 + T_proc,1`. -/
def recentK (y y0 margin p : Nat) : Nat := (y + margin - y0) / p + 1

/-- `recentK` gives an occasion earlier than `y0 − (T_proc,0 + T_proc,1)`, and no
smaller positive `k` does. -/
theorem recentK_spec (y y0 margin p : Nat) (hp : 0 < p) :
    y + margin < y0 + recentK y y0 margin p * p ∧
      ∀ k, 1 ≤ k → y + margin < y0 + k * p → recentK y y0 margin p ≤ k := by
  unfold recentK
  constructor
  · have h1 := Nat.div_add_mod (y + margin - y0) p
    have h2 := Nat.mod_lt (y + margin - y0) hp
    rw [Nat.succ_mul, Nat.mul_comm ((y + margin - y0) / p)]
    omega
  · intro k hk h
    have h1 : (y + margin - y0) / p < k := by
      rw [Nat.div_lt_iff_lt_mul hp]
      have : 0 < k * p := Nat.mul_pos hk hp
      omega
    omega

/-- The monitored sensing occasions `t'_{y − k · P'}` of one candidate slot and one
period: `k` is the most recent occasion before the first candidate slot `y0`
(minus the processing time), and also the one before when
`sl-Additional-PBPS-Occasion` is configured; occasions earlier than `n − T_0` are
not monitored. -/
@[req "REQ-38214-8.1.4-030" "REQ-38214-8.1.4-031" "REQ-38214-8.1.4-069" "REQ-38214-8.1.4-070"]
def pbpsOccasions (y y0 margin p n t0 : Nat) (additional : Bool) : List Nat :=
  let k := recentK y y0 margin p
  let ks := if additional then [k, k + 1] else [k]
  (ks.filter fun k => decide (k * p ≤ y ∧ n ≤ y - k * p + t0)).map fun k => y - k * p

/-- Every monitored occasion is earlier than the first candidate slot by more than
the processing time, and not earlier than `n − T_0`. -/
theorem pbpsOccasions_spec (y y0 margin p n t0 : Nat) (a : Bool) (m : Nat) (hp : 0 < p)
    (h : m ∈ pbpsOccasions y y0 margin p n t0 a) : m + margin < y0 ∧ n ≤ m + t0 := by
  simp only [pbpsOccasions, List.mem_map, List.mem_filter, decide_eq_true_eq] at h
  obtain ⟨k, ⟨hk, hk1, hk2⟩, rfl⟩ := h
  refine ⟨?_, hk2⟩
  have hspec := (recentK_spec y y0 margin p hp).1
  have hmono : recentK y y0 margin p * p ≤ k * p := by
    apply Nat.mul_le_mul_right
    split at hk
    · rcases List.mem_cons.mp hk with rfl | h'
      · exact Nat.le_refl _
      · have := List.mem_singleton.mp h'; omega
    · have := List.mem_singleton.mp hk; omega
  omega

/-- The UE monitors the slots `t'_{y − k · P'_reserve}` of its candidate slots,
`P'_reserve` being `P_reserve` in logical slots (clause 8.1.7), and also the
additional occasions of `sl-Additional-PBPS-Occasion`. -/
@[req "REQ-38214-8.1.4-029" "REQ-38214-8.1.4-066"]
def pbpsSlots (tMax y0 margin n t0 : Nat) (additional : Bool) (selected periods : List Nat) :
    List Nat :=
  selected.flatMap fun y =>
    periods.flatMap fun p =>
      pbpsOccasions y y0 margin (periodInLogicalSlots tMax p) n t0 additional

/-! ### Contiguous partial sensing -/

/-- `M`, the size of the contiguous partial sensing window: the configured value,
else 31 logical slots. -/
@[req "REQ-38214-8.1.4-032" "REQ-38214-8.1.4-072" "REQ-38214-8.1.4-074"]
def cpsWindowPeriodic (configured : Option Nat) : Nat := configured.getD 31

/-- The same for aperiodic transmissions (`sl-CPS-WindowAperiodic`). -/
@[req "REQ-38214-8.1.4-033" "REQ-38214-8.1.4-076" "REQ-38214-8.1.4-078"]
def cpsWindowAperiodic (configured : Option Nat) : Nat := configured.getD 31

/-- The contiguous partial sensing window `[n + T_A, n + T_B]` of a periodic
transmission: from `M` logical slots before the first candidate slot `y0` to
`T_proc,0 + T_proc,1` slots before it. -/
@[req "REQ-38214-8.1.4-071"]
def cpsWindow (y0 m margin : Nat) : Nat × Nat := (y0 - m, y0 - margin)

/-- With aperiodic transmission `T_A` and `T_B` are chosen so that the UE has
sensing results starting at least `M` slots before `y0` and ending at
`T_proc,0 + T_proc,1` slots before it. -/
@[req "REQ-38214-8.1.4-075"]
def cpsWindowValid (ta tb y0 m margin : Nat) : Bool := decide (ta + m ≤ y0 ∧ tb + margin = y0)

/-- The minimum window of the periodic case satisfies the aperiodic condition. -/
theorem cpsWindow_valid (y0 m margin : Nat) (h : m ≤ y0) (h2 : margin ≤ y0) :
    cpsWindowValid (cpsWindow y0 m margin).1 (cpsWindow y0 m margin).2 y0 m margin = true := by
  simp only [cpsWindow, cpsWindowValid]
  exact decide_eq_true (by omega)

/-- When `M` slots cannot be guaranteed for an aperiodic transmission, the UE
either continues with step 3 or selects randomly. -/
inductive AfterShortCps where
  | continueStep3
  | randomSelection
  deriving DecidableEq, Repr

/-- The allowed behaviours when the CPS window is too short. -/
@[req "REQ-38214-8.1.4-079"]
def shortCpsBehaviour (periodMs : Nat) : List AfterShortCps :=
  if periodMs = 0 then [.continueStep3, .randomSelection] else [.continueStep3]

/-! ### Partial sensing and sidelink DRX -/

/-- Reception of PSCCH and RSRP measurement in SL DRX inactive time, when
`sl-PartialSensingInactiveTime` is enabled: only the default (most recent)
periodic sensing occasion, or at least `M` slots of contiguous sensing. -/
@[req "REQ-38214-8.1.4-034" "REQ-38214-8.1.4-080" "REQ-38214-8.1.4-081"]
def inactiveTimeSensing (enabled : Bool) (periodicOccasions cpsSlots : List Nat) (m : Nat) :
    List Nat × List Nat :=
  if enabled then (periodicOccasions.take 1, cpsSlots.take m) else ([], [])

/-! ### Re-evaluation and pre-emption with partial sensing -/

/-- In the `q`-th reservation period, `S_A` is initialised to the candidate slots
`t'_{y + q · P'}` of the initial selection from the first one not before
`n + T_3`. -/
@[req "REQ-38214-8.1.4-151" "REQ-38214-8.1.4-152"]
def reevaluationSlotsPeriodic (initial : List Nat) (q period n t3 : Nat) : List Nat :=
  (initial.map (· + q * period)).filter fun y => decide (n + t3 ≤ y)

/-- The remaining candidate slots keep their offset from the initial selection. -/
theorem mem_reevaluationSlotsPeriodic (l : List Nat) (q p n t3 y : Nat)
    (h : y ∈ reevaluationSlotsPeriodic l q p n t3) :
    n + t3 ≤ y ∧ ∃ x ∈ l, y = x + q * p := by
  simp only [reevaluationSlotsPeriodic, List.mem_filter, List.mem_map, decide_eq_true_eq] at h
  obtain ⟨⟨x, hx, rfl⟩, h2⟩ := h
  exact ⟨h2, x, hx, rfl⟩

/-- Periodic-based partial sensing for re-evaluation uses the same `k` and periods
as the initial selection, relative to the first remaining candidate slot `y_i`;
the slots of own transmissions are skipped. -/
@[req "REQ-38214-8.1.4-150" "REQ-38214-8.1.4-153"]
def reevaluationPbps (tMax yi margin n t0 : Nat) (additional : Bool) (remaining periods ownTx : List Nat) :
    List Nat :=
  (pbpsSlots tMax yi margin n t0 additional remaining periods).filter fun m => !ownTx.contains m

/-- Contiguous partial sensing for re-evaluation: from `M` slots before `y_i` to
`T_proc,0 + T_proc,1` slots before it, without own transmissions. -/
@[req "REQ-38214-8.1.4-154" "REQ-38214-8.1.4-155"]
def reevaluationCps (yi margin : Nat) (configured : Option Nat) (ownTx : List Nat) : List Nat :=
  let m := cpsWindowPeriodic configured
  (windowSlots (yi - m) 0 (m - margin)).filter fun s => !ownTx.contains s

/-- For an aperiodic transmission, `S_A` is initialised to the remaining `Y'`
slots from the first one not before `n + T_3`; performing periodic sensing after
the selection is left to the UE when multiple reservations are enabled. -/
@[req "REQ-38214-8.1.4-156" "REQ-38214-8.1.4-157" "REQ-38214-8.1.4-158"]
def reevaluationSlotsAperiodic (selected : List Nat) (n t3 : Nat) : List Nat :=
  selected.filter fun y => decide (n + t3 ≤ y)

/-- The window used by that sensing: from at least `M` slots before `y_i`, or,
when `M` slots cannot be guaranteed, from the trigger slot of the initial
selection, up to `T_proc,0 + T_proc,1` slots before `y_i`. -/
@[req "REQ-38214-8.1.4-159" "REQ-38214-8.1.4-160" "REQ-38214-8.1.4-161"]
def reevaluationWindowAperiodic (yi margin triggerSlot : Nat) (configured : Option Nat) :
    Nat × Nat :=
  let m := cpsWindowAperiodic configured
  (if triggerSlot + m ≤ yi then yi - m else triggerSlot, yi - margin)

/-- Re-evaluation and pre-emption checking use every sensing result after
`n − T_0`. -/
@[req "REQ-38214-8.1.4-162"]
def sensingResultsAfter (n t0 : Nat) (rx : List ReceivedSci) : List ReceivedSci :=
  rx.filter fun s => decide (n ≤ s.slot + t0)

/-! ### Coexistence with LTE sidelink (steps 2LTE to 6LTE) -/

/-- The LTE information used: the subframes `[n_LTE − T_start, n_LTE − T_end]`,
`T_start = 1100 ms`, with `T_end ≤ T_proc,2 = 4 + T` ms (`T ≤ 4`). -/
@[req "REQ-38214-8.1.4-082"]
def lteWindow (nLte tEnd : Nat) : Nat × Nat := (nLte - 1100, nLte - tEnd)

/-- `T_end` chosen by the UE. -/
def lteEndValid (tEnd t : Nat) : Bool := decide (t ≤ 4 ∧ tEnd ≤ 4 + t)

/-- Information is used only if the NR radio access knows it at the latest `T` ms
before slot `n` (`knownAt`, `nMs` in ms). -/
@[req "REQ-38214-8.1.4-083" "REQ-38214-8.1.4-084"]
def lteKnownInTime (knownAt nMs t : Nat) : Bool := decide (knownAt + t ≤ nMs)

/-- The LTE thresholds `Th_LTE` and `Th_LTEPSFCH` are read like `Th`; without
`sl-NRPSFCH-EUTRA-ThresRSRP-List` every `Th_LTEPSFCH` is minus infinity. -/
@[req "REQ-38214-8.1.4-036" "REQ-38214-8.1.4-037" "REQ-38214-8.1.4-087" "REQ-38214-8.1.4-088"]
def lteThresholds (pssch : List Int) (psfch : Option (List Int)) (pi pj : Nat) :
    Int × Option Int :=
  (thresholdOf pssch pi pj, psfch.map fun l => thresholdOf l pi pj)

/-- An RSRP compared with `Th_LTEPSFCH` (`none` is minus infinity). -/
@[req "REQ-38214-8.1.4-089"]
def abovePsfchThreshold (th : Option Int) (rsrp : Int) : Bool :=
  match th with
  | some t => decide (t < rsrp)
  | none => true

/-- A received or missed LTE reservation: whether it overlaps a candidate
(determined by TS 36.213 clause 14). -/
structure LteReservation where
  prio : Nat
  rsrp : Int
  /-- Subframe was not monitored. -/
  missed : Bool
  /-- Candidates overlapping the reserved LTE resources. -/
  overlapsData : Candidate → Bool
  /-- Candidates whose PSFCH slots overlap the reserved LTE subframes. -/
  overlapsPsfch : Candidate → Bool

/-- Step 5LTE1: on a pool overlapping an LTE pool, a candidate is excluded if an
unmonitored LTE subframe with a hypothetical reservation would overlap it. -/
@[req "REQ-38214-8.1.4-094" "REQ-38214-8.1.4-095" "REQ-38214-8.1.4-096" "REQ-38214-8.1.4-097"]
def excluded5Lte1 (poolOverlapsLte : Bool) (res : List LteReservation) (c : Candidate) : Bool :=
  poolOverlapsLte && res.any fun r => r.missed && r.overlapsData c

/-- Step 5LTE2: the UE's own LTE V2X grant with a higher priority (lower value)
than `prio_TX` blocks the overlapping candidates; for a lower priority grant it is
up to the UE. -/
@[req "REQ-38214-8.1.4-098" "REQ-38214-8.1.4-099" "REQ-38214-8.1.4-100" "REQ-38214-8.1.4-101"]
def excluded5Lte2 (ownGrant : Option (Nat × (Candidate → Bool))) (prioTx : Nat)
    (alsoLower : Bool) (c : Candidate) : Bool :=
  match ownGrant with
  | none => false
  | some (p, ov) => ov c && (decide (p < prioTx) || alsoLower)

/-- Step 5LTE3: with PSFCH resources, a received LTE SCI above `Th_LTEPSFCH`
excludes candidates whose PSFCH slots it overlaps. -/
@[req "REQ-38214-8.1.4-102" "REQ-38214-8.1.4-103" "REQ-38214-8.1.4-104" "REQ-38214-8.1.4-105"]
def excluded5Lte3 (hasPsfch : Bool) (th : Nat → Nat → Option Int) (prioTx : Nat)
    (res : List LteReservation) (c : Candidate) : Bool :=
  hasPsfch && res.any fun r =>
    !r.missed && abovePsfchThreshold (th r.prio prioTx) r.rsrp && r.overlapsPsfch c

/-- Step 6LTE: a received LTE SCI above `Th_LTE` excludes the candidates it
overlaps; step 7 raises `Th_LTE` with `Th`. -/
@[req "REQ-38214-8.1.4-115" "REQ-38214-8.1.4-116" "REQ-38214-8.1.4-117" "REQ-38214-8.1.4-118"]
def excluded6Lte (th : Nat → Nat → Int) (offset : Int) (prioTx : Nat)
    (res : List LteReservation) (c : Candidate) : Bool :=
  res.any fun r => !r.missed && decide (th r.prio prioTx + offset < r.rsrp) && r.overlapsData c

/-- `Q` of an LTE reservation with period `100 · P_rsvp_RX`. -/
@[req "REQ-38214-8.1.4-119"]
def lteReservationQ (tscal prx nDiff prxSlots : Nat) : Nat :=
  if 100 * prx < tscal ∧ nDiff ≤ prxSlots then (tscal + 100 * prx - 1) / (100 * prx) else 1

/-! ### Checks -/

#guard sensingModes ⟨true, true, false, true, true⟩ = [.periodicPartial, .contiguousPartial]
#guard recentK 200 195 4 20 = 1
#guard pbpsOccasions 200 195 4 20 200 100 true = [180, 160]
#guard reevaluationSlotsPeriodic [10, 12] 1 100 105 6 = [112]

end FiveGLean.TS38214.Sidelink
