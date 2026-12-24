/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.RestCommon
import FiveGLean.TS38321.UlCommon
import FiveGLean.TS38321.Bwp

/-!
# TS 38.321 clause 5.21: LBT operation (consistent LBT failure recovery)

In plain words: on unlicensed spectrum the physical layer listens before transmitting and tells
the MAC entity each time it had to give up because the channel was busy (an "LBT failure
indication"). The MAC entity counts the indications per Serving Cell (`LBT_COUNTER`); each one
restarts `lbt-FailureDetectionTimer`. When the count reaches `lbt-FailureInstanceMaxCount`, a
"consistent LBT failure" is triggered for the active uplink bandwidth part. On the SpCell the UE
then moves to another uplink bandwidth part that has PRACH occasions and has not failed, and
performs Random Access there; if every such bandwidth part has failed, the upper layers are told.
On an SCell the failure is reported to the network with the LBT failure MAC CE (or a scheduling
request if no uplink room is available in a healthy cell). The count goes back to zero when the
timer expires, when all failures are cancelled, or when the configuration changes.

One machine per Serving Cell configured with `lbt-FailureRecoveryConfig` (`LbtConfig.spCell`
tells which kind). One tick is 1 ms. The decision of which MAC CE or scheduling request to
generate involves all cells and is the function `lbtCeDecision`.

Main theorems:

* `lbt_bound`: while no consistent LBT failure is triggered in the cell, `LBT_COUNTER` is strictly
  below `lbt-FailureInstanceMaxCount` (invariant of the machine, for every sequence of events).
* `lbtHandle_failure_triggers`: the indication that brings the counter to the maximum triggers a
  consistent LBT failure for the active UL BWP.
* `lbtHandle_expiry_resets`: expiry of `lbt-FailureDetectionTimer` sets the counter to 0.
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Spec

/-- Configuration of the consistent LBT failure recovery of a Serving Cell. -/
structure LbtConfig where
  /-- `lbt-FailureInstanceMaxCount`. -/
  maxCount : Nat := 1
  /-- `lbt-FailureDetectionTimer` in ms. -/
  detectionTimer : Nat := 1
  /-- The Serving Cell is the SpCell. -/
  spCell : Bool := true
  /-- The UL BWPs of the cell, on the same carrier, configured with PRACH occasions, in the order
  of preference of the implementation (the specification leaves the choice open). -/
  prachBwps : List Nat := []
  deriving Repr

inductive LbtTimer where
  | lbtFailureDetectionTimer
  deriving Repr, DecidableEq, Inhabited

instance : Enum LbtTimer where
  all := [.lbtFailureDetectionTimer]
  complete t := by cases t; decide
  nodup := by decide

/-- State: `LBT_COUNTER` (initially 0), the UL BWPs with a triggered consistent LBT failure and the
active UL BWP. -/
structure LbtState where
  counter : Nat := 0
  triggered : List Nat := []
  activeBwp : Nat := 0
  deriving Repr, DecidableEq

inductive LbtInput where
  /-- LBT failure indication from the lower layers. -/
  | lbtFailure
  /-- The UL BWP `bwp` of the cell becomes the active one, under the conditions `c` of
  clause 5.15.1. -/
  | bwpActivated (bwp : Nat) (c : BwpCond)
  /-- `lbt-FailureDetectionTimer` or `lbt-FailureInstanceMaxCount` reconfigured by upper layers. -/
  | timerOrCountReconfigured
  /-- `lbt-FailureRecoveryConfig` reconfigured by upper layers for this Serving Cell. -/
  | recoveryConfigReconfigured
  /-- The Random Access procedure is considered successfully completed in the SpCell. -/
  | raSuccess
  /-- A MAC PDU including the LBT failure MAC CE is transmitted. `lbtIndicationReceived`: an LBT
  failure indication was received from the lower layers for it; `indicatedThisCell`: the
  consistent LBT failure of this Serving Cell was indicated in the CE. -/
  | lbtCeTransmitted (lbtIndicationReceived indicatedThisCell : Bool)
  deriving Repr, DecidableEq

inductive LbtOutput where
  /-- Trigger consistent LBT failure for this UL BWP. -/
  | triggered (bwp : Nat)
  /-- Indicate consistent LBT failure to upper layers. -/
  | indicateUpper
  | stopRandomAccess
  | switchUlBwp (bwp : Nat)
  /-- Initiate a Random Access procedure as specified in clause 5.1.1. -/
  | initiateRandomAccess
  deriving Repr, DecidableEq

/-- Cancel all the triggered consistent LBT failures of the cell. The counter is set to 0 when
triggered failures of the cell are cancelled; with none triggered nothing is cancelled and the
state is unchanged. -/
def LbtState.cancelAll (s : LbtState) : LbtState :=
  if s.triggered = [] then s else { s with counter := 0, triggered := [] }

/-- On the SpCell, after a consistent LBT failure was triggered (`s1` already holds it): when
every UL BWP configured with PRACH occasions has failed, indicate it to upper layers; otherwise
stop the Random Access procedure, switch the active UL BWP to a UL BWP with PRACH occasions and no
failure, and initiate Random Access. -/
def lbtRecover (cfg : LbtConfig) (s1 : LbtState) : LbtState × List LbtOutput :=
  if cfg.spCell then
    if cfg.prachBwps.all (· ∈ s1.triggered) then (s1, [.indicateUpper])
    else
      match cfg.prachBwps.find? (fun b => b ∉ s1.triggered) with
      | some b => ({ s1 with activeBwp := b }, [.stopRandomAccess, .switchUlBwp b, .initiateRandomAccess])
      | none => (s1, [])
  else (s1, [])

theorem lbtRecover_fields (cfg : LbtConfig) (s1 : LbtState) :
    (lbtRecover cfg s1).1.counter = s1.counter ∧ (lbtRecover cfg s1).1.triggered = s1.triggered := by
  unfold lbtRecover
  split
  · split
    · exact ⟨rfl, rfl⟩
    · split <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- Reaction to an LBT failure indication (the requirements are linked to
`lbtServingCellOnIndication`, which adds the conditions of the Serving Cell). -/
def lbtOnFailure (cfg : LbtConfig) (s : LbtState) :
    LbtState × List (TimerCmd LbtTimer) × List LbtOutput :=
  let tmr : List (TimerCmd LbtTimer) := [.start .lbtFailureDetectionTimer cfg.detectionTimer]
  let c := s.counter + 1
  if cfg.maxCount ≤ c then
    let tr := if s.activeBwp ∈ s.triggered then s.triggered else s.triggered ++ [s.activeBwp]
    let r := lbtRecover cfg { s with counter := c, triggered := tr }
    (r.1, tmr, [.triggered s.activeBwp] ++ r.2)
  else ({ s with counter := c }, tmr, [])

theorem lbtOnFailure_state (cfg : LbtConfig) (s : LbtState) (h : cfg.maxCount ≤ s.counter + 1) :
    (lbtOnFailure cfg s).1.counter = s.counter + 1 ∧ s.activeBwp ∈ (lbtOnFailure cfg s).1.triggered := by
  have hf := lbtRecover_fields cfg
    { s with counter := s.counter + 1,
             triggered := if s.activeBwp ∈ s.triggered then s.triggered else s.triggered ++ [s.activeBwp] }
  simp only [lbtOnFailure, h, ite_true]
  refine ⟨hf.1, ?_⟩
  rw [hf.2]
  by_cases hm : s.activeBwp ∈ s.triggered <;> simp [hm]

/-- On the SpCell, when the failure indication brings `LBT_COUNTER` to the maximum and
consistent LBT failure is then triggered in every UL BWP with PRACH occasions, it is
indicated to upper layers. -/
@[req "REQ-38321-5.21.2-006"]
theorem lbtOnFailure_indicates (cfg : LbtConfig) (s : LbtState)
    (h : cfg.maxCount ≤ s.counter + 1) (hsp : cfg.spCell = true)
    (hall : ∀ b ∈ cfg.prachBwps, b ∈ (lbtOnFailure cfg s).1.triggered) :
    LbtOutput.indicateUpper ∈ (lbtOnFailure cfg s).2.2 := by
  simp only [lbtOnFailure, h, ite_true, (lbtRecover_fields cfg _).2] at hall ⊢
  have ha := List.all_eq_true.mpr fun b hb => decide_eq_true (hall b hb)
  simp only [lbtRecover, hsp, ite_true, ha]
  simp

/-- In the same case with a UL BWP with PRACH occasions left without consistent LBT failure:
the Random Access procedure is stopped, the active UL BWP is switched to such a BWP and
Random Access is initiated. -/
@[req "REQ-38321-5.21.2-007" "REQ-38321-5.21.2-008" "REQ-38321-5.21.2-009"]
theorem lbtOnFailure_switches (cfg : LbtConfig) (s : LbtState)
    (h : cfg.maxCount ≤ s.counter + 1) (hsp : cfg.spCell = true)
    (b : Nat) (hb : b ∈ cfg.prachBwps) (hn : b ∉ (lbtOnFailure cfg s).1.triggered) :
    ∃ b' ∈ cfg.prachBwps, b' ∉ (lbtOnFailure cfg s).1.triggered ∧
      (lbtOnFailure cfg s).1.activeBwp = b' ∧
      LbtOutput.stopRandomAccess ∈ (lbtOnFailure cfg s).2.2 ∧
      LbtOutput.switchUlBwp b' ∈ (lbtOnFailure cfg s).2.2 ∧
      LbtOutput.initiateRandomAccess ∈ (lbtOnFailure cfg s).2.2 := by
  simp only [lbtOnFailure, h, ite_true, (lbtRecover_fields cfg _).2] at hn ⊢
  generalize htr : (if s.activeBwp ∈ s.triggered then s.triggered
    else s.triggered ++ [s.activeBwp]) = tr at hn ⊢
  have ha : cfg.prachBwps.all (· ∈ tr) = false := by
    rw [List.all_eq_false]
    exact ⟨b, hb, by simpa using hn⟩
  cases hf : cfg.prachBwps.find? (fun b => b ∉ tr) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (hf b hb) (by simpa using hn)
  | some b' =>
    refine ⟨b', List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf, ?_⟩
    simp only [lbtRecover, hsp, ite_true, ha, Bool.false_eq_true, ite_false, hf]
    simp

/-- The handler. -/
@[req "REQ-38321-5.21.2-010" "REQ-38321-5.21.2-015" "REQ-38321-5.21.2-016"
  "REQ-38321-5.21.2-017"]
def lbtHandle (cfg : LbtConfig) (_ : TCtx LbtTimer) (s : LbtState) :
    TEvent LbtInput LbtTimer → LbtState × List (TimerCmd LbtTimer) × List LbtOutput
  | .input .lbtFailure => lbtOnFailure cfg s
  | .input (.bwpActivated bwp c) =>
    if c.isActive then
      ({ s with counter := 0, activeBwp := bwp }, [.stop .lbtFailureDetectionTimer], [])
    else ({ s with activeBwp := bwp }, [], [])
  | .input .timerOrCountReconfigured => ({ s with counter := 0 }, [], [])
  | .input .recoveryConfigReconfigured => (s.cancelAll, [], [])
  | .input .raSuccess => if cfg.spCell then (s.cancelAll, [], []) else (s, [], [])
  | .input (.lbtCeTransmitted ind this) =>
    if !cfg.spCell && !ind && this then (s.cancelAll, [], []) else (s, [], [])
  | .expiry .lbtFailureDetectionTimer => ({ s with counter := 0 }, [], [])

def lbtMachine (cfg : LbtConfig) : TimedMachine LbtState LbtInput LbtOutput LbtTimer where
  init := {}
  handle := lbtHandle cfg

/-- The invariant: while the counter has reached the maximum, a consistent LBT failure is
triggered in the cell. Equivalently: with none triggered, the counter is below the maximum. -/
def LbtState.Bounded (cfg : LbtConfig) (s : LbtState) : Prop :=
  cfg.maxCount ≤ s.counter → s.triggered ≠ []

theorem lbtOnFailure_bounded (cfg : LbtConfig) (s : LbtState) (_h : s.Bounded cfg) :
    (lbtOnFailure cfg s).1.Bounded cfg := by
  by_cases hc : cfg.maxCount ≤ s.counter + 1
  · obtain ⟨_, h2⟩ := lbtOnFailure_state cfg s hc
    intro _ hnil
    rw [hnil] at h2
    simp at h2
  · intro h2
    have : (lbtOnFailure cfg s).1.counter = s.counter + 1 := by simp [lbtOnFailure, hc]
    omega

theorem LbtState.cancelAll_bounded (cfg : LbtConfig) (s : LbtState) (h : s.Bounded cfg)
    (hpos : 0 < cfg.maxCount) : s.cancelAll.Bounded cfg := by
  unfold LbtState.cancelAll
  split
  · exact h
  · simp [LbtState.Bounded]; omega

/-- The invariant holds for every event of the machine (hence, by `toMachine_stable_st`, for
every sequence of inputs and ticks). -/
theorem lbtHandle_bounded (cfg : LbtConfig) (ctx : TCtx LbtTimer) (s : LbtState)
    (e : TEvent LbtInput LbtTimer) (h : s.Bounded cfg) (hpos : 0 < cfg.maxCount) :
    (lbtHandle cfg ctx s e).1.Bounded cfg := by
  cases e with
  | input i =>
    cases i with
    | lbtFailure => exact lbtOnFailure_bounded cfg s h
    | bwpActivated bwp c =>
      unfold lbtHandle
      by_cases hc : c.isActive = true
      · simp only [hc, ite_true, LbtState.Bounded]; intro h2; omega
      · simp only [hc]; exact h
    | timerOrCountReconfigured => simp [lbtHandle, LbtState.Bounded]; omega
    | recoveryConfigReconfigured => simp only [lbtHandle]; exact s.cancelAll_bounded cfg h hpos
    | raSuccess =>
      unfold lbtHandle
      by_cases hs : cfg.spCell = true
      · simp only [hs, ite_true]; exact s.cancelAll_bounded cfg h hpos
      · simp [hs]; exact h
    | lbtCeTransmitted a b =>
      unfold lbtHandle
      by_cases hc : (!cfg.spCell && !a && b) = true
      · simp only [hc, ite_true]; exact s.cancelAll_bounded cfg h hpos
      · simp only [hc]; exact h
  | expiry t =>
    cases t
    simp [lbtHandle, LbtState.Bounded]; omega

/-- Bound theorem: with a positive `lbt-FailureInstanceMaxCount`, as long as no consistent LBT
failure is triggered in the cell, `LBT_COUNTER < lbt-FailureInstanceMaxCount`, for every
sequence of inputs and clock ticks of the machine, in whatever order simultaneous expiries are
handled. -/
theorem lbt_bound (cfg : LbtConfig) (hpos : 0 < cfg.maxCount) (ord : ExpiryOrder LbtTimer)
    (is : List (TInput LbtInput)) :
    let m := (lbtMachine cfg).toMachine ord
    (m.run m.init is).1.st.triggered = [] → (m.run m.init is).1.st.counter < cfg.maxCount := by
  intro m h
  have hb := Machine.invariant (m := m) (P := fun s => s.st.Bounded cfg)
    (by intro h0; exact absurd h0 (by simp [m, TimedMachine.toMachine, lbtMachine]; omega))
    (toMachine_stable_st (lbtMachine cfg) ord (fun s => s.Bounded cfg)
      (fun ctx s e hs => lbtHandle_bounded cfg ctx s e hs hpos)) is
  exact Nat.lt_of_not_le fun hge => hb hge h

/-- An LBT failure indication that brings the counter to the maximum triggers a consistent LBT
failure for the active UL BWP. -/
theorem lbtHandle_failure_triggers (cfg : LbtConfig) (ctx : TCtx LbtTimer) (s : LbtState)
    (h : cfg.maxCount ≤ s.counter + 1) :
    LbtOutput.triggered s.activeBwp ∈ (lbtHandle cfg ctx s (.input .lbtFailure)).2.2 ∧
      s.activeBwp ∈ (lbtHandle cfg ctx s (.input .lbtFailure)).1.triggered := by
  refine ⟨?_, (lbtOnFailure_state cfg s h).2⟩
  simp [lbtHandle, lbtOnFailure, h]

/-- A BWP is activated, its Serving Cell has not the dormant BWP as active DL BWP and is not
the PSCell of a deactivated SCG, with `lbt-FailureRecoveryConfig` configured (the entity
exists): `lbt-FailureDetectionTimer` is stopped, `LBT_COUNTER` is set to 0 and the LBT failure
indications that follow are counted. -/
@[req "REQ-38321-5.15.1-013" "REQ-38321-5.15.1-014" "REQ-38321-5.15.1-015"]
theorem lbtHandle_bwpActivated (cfg : LbtConfig) (ctx : TCtx LbtTimer) (s : LbtState) (bwp : Nat)
    (c : BwpCond) (h : c.isActive = true) :
    let r := lbtHandle cfg ctx s (.input (.bwpActivated bwp c))
    r.2.1 = [.stop .lbtFailureDetectionTimer] ∧ r.1.counter = 0 ∧
      (lbtHandle cfg ctx r.1 (.input .lbtFailure)).1.counter = 1 := by
  have hn : (lbtOnFailure cfg { s with counter := 0, activeBwp := bwp }).1.counter = 1 := by
    unfold lbtOnFailure
    by_cases hm : cfg.maxCount ≤ 1
    · simp only [Nat.zero_add, hm, ite_true]
      exact (lbtRecover_fields cfg _).1
    · simp [hm]
  simp only [lbtHandle, h, ite_true]
  exact ⟨trivial, trivial, hn⟩

/-- Below the maximum an indication only counts and restarts the timer. -/
theorem lbtHandle_failure_below (cfg : LbtConfig) (ctx : TCtx LbtTimer) (s : LbtState)
    (h : s.counter + 1 < cfg.maxCount) :
    lbtHandle cfg ctx s (.input .lbtFailure) =
      ({ s with counter := s.counter + 1 }, [.start .lbtFailureDetectionTimer cfg.detectionTimer], []) := by
  have : ¬ cfg.maxCount ≤ s.counter + 1 := by omega
  simp [lbtHandle, lbtOnFailure, this]

theorem lbtHandle_expiry_resets (cfg : LbtConfig) (ctx : TCtx LbtTimer) (s : LbtState) :
    (lbtHandle cfg ctx s (.expiry .lbtFailureDetectionTimer)).1.counter = 0 := rfl

/-- Cancelling all the triggered failures of a cell resets the counter. -/
theorem LbtState.cancelAll_counter (s : LbtState) (h : s.triggered ≠ []) :
    s.cancelAll.counter = 0 ∧ s.cancelAll.triggered = [] := by
  simp [LbtState.cancelAll, h]

/-- Without a triggered failure nothing is cancelled and the counter is kept. -/
theorem LbtState.cancelAll_none (s : LbtState) (h : s.triggered = []) : s.cancelAll = s := by
  simp [LbtState.cancelAll, h]

/-! ## The LBT failure MAC CE (clause 5.21.2) -/

inductive LbtCeAction where
  /-- Instruct the Multiplexing and Assembly procedure to generate the LBT failure MAC CE. -/
  | generateCe
  /-- Trigger a Scheduling Request for the LBT failure MAC CE. -/
  | triggerSr
  deriving Repr, DecidableEq

/-- A Serving Cell as seen by the MAC CE decision: its LBT state (none for a cell without
`lbt-FailureRecoveryConfig`, which never triggers), whether it is the SpCell, and whether
UL-SCH resources are available for a new transmission in it that can accommodate the LBT
failure MAC CE plus its subheader as a result of logical channel prioritization. -/
structure LbtCell where
  state : Option LbtState := none
  spCell : Bool := false
  fits : Bool := false
  deriving Repr

/-- A consistent LBT failure has been triggered, and not cancelled, in the cell. -/
def LbtCell.failed (c : LbtCell) : Bool :=
  match c.state with
  | some s => !s.triggered.isEmpty
  | none => false

/-- What the MAC entity does about triggered consistent LBT failures, over its Serving Cells.
With only the SpCell failed and no room, nothing is generated and no scheduling request is
triggered (the SpCell recovers by Random Access). -/
@[req "REQ-38321-5.21.2-012" "REQ-38321-5.21.2-013" "REQ-38321-5.21.2-014"]
def lbtCeDecision (cells : List LbtCell) : Option LbtCeAction :=
  if cells.any (fun c => c.spCell && c.failed && c.fits) then some .generateCe
  else if cells.any (fun c => !c.spCell && c.failed) then
    (if cells.any (fun c => !c.failed && c.fits) then some .generateCe else some .triggerSr)
  else none

/-- Nothing is done exactly when the SpCell has no failure that fits in its own resources and no
SCell has a failure. -/
theorem lbtCeDecision_none_iff (cells : List LbtCell) :
    lbtCeDecision cells = none ↔
      cells.any (fun c => c.spCell && c.failed && c.fits) = false ∧
        cells.any (fun c => !c.spCell && c.failed) = false := by
  unfold lbtCeDecision
  cases cells.any (fun c => c.spCell && c.failed && c.fits) <;>
    cases cells.any (fun c => !c.spCell && c.failed) <;>
    cases cells.any (fun c => !c.failed && c.fits) <;> simp

end FiveGLean.TS38321
