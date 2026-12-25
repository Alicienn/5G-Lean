/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.RaProcedure

/-!
# TS 38.321 clauses 5.1.3 and 5.1.3a: what an LBT failure does, action by action

The handler of an LBT failure counts the failure and then goes on with the procedure. These
statements spell out each action of the clause on that handler: the counter, the problem
indication, the new resource selection and the initialization on the fall back to 4-step RA.
-/

namespace FiveGLean.TS38321

open FiveGLean.Core

private theorem applyPrio4_raType (src : RaPrioSources) (v : RaVars) (a b : Bool) :
    (applyPrio4 src v a b).raType = v.raType := by
  unfold applyPrio4 prio4Bfr prio4Dedicated prio4BothSlicing prio4BothAi prio4SlicingOnly
    prio4AiOnly
  cases src.bfr <;> cases src.dedicated <;> cases src.slicing <;> cases src.accessIdentity <;>
    cases a <;> cases b <;> cases src.enableSlicing <;> rfl

private theorem initTypeVars_raType4 (cfg : RaConfig) (v : RaVars) (trig : RaTrigger)
    (b d : Bool) (ht : v.raType = .fourStep) :
    (initTypeVars cfg v trig false b d).raType = .fourStep := by
  simp only [initTypeVars, ht, applyPrio4_raType, Bool.false_eq_true, ite_false]
  unfold initFourStepBfr initFourStepBase
  split <;> exact ht

private theorem applyRoSwitch_raType (cfg : RaConfig) (v : RaVars) (sw : RoSwitch)
    (trig : RaTrigger) (b d : Bool) (ht : v.raType = .fourStep) :
    (applyRoSwitch cfg v sw trig b d).raType = .fourStep := by
  unfold applyRoSwitch applyRoSwitchToFirst applyRoSwitchToSecond
  cases sw.newRo <;> dsimp only <;> split
  all_goals first
    | exact ht
    | exact initTypeVars_raType4 _ _ _ _ _ ht

private theorem initTypeVars_raType4_sw (cfg : RaConfig) (v : RaVars) (trig : RaTrigger)
    (sw b d : Bool) (ht : v.raType = .fourStep) :
    (initTypeVars cfg v trig sw b d).raType = .fourStep := by
  cases sw
  · exact initTypeVars_raType4 _ _ _ _ _ ht
  · simp only [initTypeVars, ht, applyPrio4_raType, ite_true]
    unfold initFourStepBfr initFourStepBase
    split <;> exact ht

/-- A switch of set after a failed attempt keeps the Random Access type of a 4-step
procedure. -/
theorem switchSets_raType (cfg : RaConfig) (s : RaState) (ht : s.v.raType = .fourStep) :
    (switchSets cfg s).v.raType = .fourStep := by
  unfold switchSets
  dsimp only
  split
  · exact ht
  · rw [ht]
    simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
    split <;> split <;> first
      | exact ht
      | exact applyRoSwitch_raType _ _ _ _ _ _ ht

/-- An LBT failure of a 4-step preamble without `lbt-FailureRecoveryConfig` whose count reaches
`preambleTransMax + 1` on the SpCell indicates a Random Access problem (clause 5.1.3). -/
@[req "REQ-38321-5.1.3-013"]
theorem raHandle_lbtFailure_fourStep_problem (cfg : RaConfig) (ctx : TCtx RaTimer) (s : RaState)
    (hp : s.phase = .preambleTx) (ht : s.v.raType = .fourStep)
    (hr : cfg.lbtFailureRecovery = false) (hs : s.onSpCell = true)
    (hm : s.v.preambleTransmissionCounter + 1 = s.v.transMax + 1) :
    RaOutput.raProblem ∈ (raHandle cfg ctx s (.input .lbtFailure)).2.2 := by
  rw [raHandle_lbtFailure_fourStep cfg ctx s hp ht hr]
  unfold onFailure ctrIncrement
  have hm' : s.v.preambleTransmissionCounter = s.v.transMax := by omega
  by_cases h2 : s.trig = .siRequest <;> simp [hm', hs, h2]

/-- When that failure does not complete the procedure, the resource selection procedure is
performed again, with the incremented counter and the set in force after a possible switch
(clause 5.1.3). -/
@[req "REQ-38321-5.1.3-016"]
theorem raHandle_lbtFailure_fourStep_reselects (cfg : RaConfig) (ctx : TCtx RaTimer)
    (s : RaState) (hp : s.phase = .preambleTx) (ht : s.v.raType = .fourStep)
    (hr : cfg.lbtFailureRecovery = false)
    (hn : ¬ (s.v.preambleTransmissionCounter = s.v.transMax ∧
      (s.trig = .siRequest ∨ s.onSpCell = false))) :
    let s1 : RaState :=
      { s with
        lastLbtFailure := true
        v := { s.v with preambleTransmissionCounter := s.v.preambleTransmissionCounter + 1 } }
    let s2 := switchSets cfg s1
    (raHandle cfg ctx s (.input .lbtFailure)).1 =
      (startSelection (cfg.forSet s2.v.setId) s2).1 := by
  intro s1 s2
  have h4 : s2.v.raType = .fourStep := switchSets_raType cfg s1 ht
  have ha : afterFailure cfg s1 false = startSelection (cfg.forSet s2.v.setId) s2 := by
    show afterFailureCore (cfg.forSet s2.v.setId) s2 false = _
    simp [afterFailureCore, h4]
  rw [raHandle_lbtFailure_fourStep cfg ctx s hp ht hr, ← ha]
  unfold onFailure ctrIncrement
  by_cases h1 : s.v.preambleTransmissionCounter = s.v.transMax
  · have h2 : ¬ (s.trig = .siRequest ∨ s.onSpCell = false) := fun h => hn ⟨h1, h⟩
    have h3 : s.onSpCell = true := by
      cases h : s.onSpCell
      · exact absurd (Or.inr h) h2
      · rfl
    have h5 : s.trig ≠ .siRequest := fun h => h2 (Or.inl h)
    simp [h1, h3, h5, s1]
  · simp [h1, s1]

/-- An LBT failure of an MSGA without `lbt-FailureRecoveryConfig` increments
`PREAMBLE_TRANSMISSION_COUNTER` by 1; the procedure then ends or goes on from that state
(clause 5.1.3a). -/
@[req "REQ-38321-5.1.3-030"]
theorem raHandle_lbtFailure_twoStep_counter (cfg : RaConfig) (ctx : TCtx RaTimer) (s : RaState)
    (hp : s.phase = .preambleTx) (ht : s.v.raType = .twoStep)
    (hr : cfg.lbtFailureRecovery = false) :
    (raHandle cfg ctx s (.input .lbtFailure)).1 =
      let n := s.v.preambleTransmissionCounter + 1
      let s1 : RaState :=
        { s with lastLbtFailure := true, v := { s.v with preambleTransmissionCounter := n } }
      (if n = s.v.transMax + 1 ∧ (s.trig == .siRequest || !s.onSpCell) = true then
        complete s1 false
      else afterFailure cfg s1 false).1 := by
  rw [raHandle_lbtFailure_twoStep cfg ctx s hp ht hr]
  unfold onFailure ctrIncrement
  by_cases h1 : s.v.preambleTransmissionCounter = s.v.transMax <;>
    by_cases h2 : s.trig = .siRequest <;> cases s.onSpCell <;> simp [h1, h2]

/-- When that failure neither completes the procedure nor reaches `msgA-TransMax + 1`, the
resource selection procedure for 2-step RA type is performed again (clause 5.1.3a). -/
@[req "REQ-38321-5.1.3-039"]
theorem raHandle_lbtFailure_twoStep_reselects (cfg : RaConfig) (ctx : TCtx RaTimer)
    (s : RaState) (hp : s.phase = .preambleTx) (ht : s.v.raType = .twoStep)
    (hr : cfg.lbtFailureRecovery = false)
    (hn : ¬ (s.v.preambleTransmissionCounter = s.v.transMax ∧
      (s.trig = .siRequest ∨ s.onSpCell = false)))
    (hf : ∀ m, s.v.msgATransMaxApplied = some m → s.v.preambleTransmissionCounter ≠ m) :
    (raHandle cfg ctx s (.input .lbtFailure)).1 =
      (startSelection2Step ((cfg.forSet s.v.setId).forSet s.v.setId)
        { s with
          lastLbtFailure := true
          v := { s.v with preambleTransmissionCounter := s.v.preambleTransmissionCounter + 1 } }).1 := by
  have hsw : ∀ t : RaState, t.v.raType = .twoStep → switchSets cfg t = t := by
    intro t htt
    unfold switchSets
    cases h : t.v.setId.bind fun i => cfg.sets.find? (·.id == i) with
    | none => rfl
    | some c => simp [htt]
  have ha : ∀ t : RaState, t.v.raType = .twoStep → t.v.setId = s.v.setId →
      t.v.msgATransMaxApplied = s.v.msgATransMaxApplied →
      t.v.preambleTransmissionCounter = s.v.preambleTransmissionCounter + 1 →
      afterFailure cfg t false =
        startSelection2Step ((cfg.forSet s.v.setId).forSet s.v.setId) t := by
    intro t h2 hi hm hc
    simp only [afterFailure, hsw t h2, afterFailureCore, hi, Bool.false_and, Bool.false_eq_true,
      ite_false, startSelection, h2]
    rw [ite_eq_right]
    cases hmm : t.v.msgATransMaxApplied with
    | none => simp
    | some m =>
      have hne := hf m (hm ▸ hmm)
      have : ¬ (t.v.preambleTransmissionCounter = m + 1) := by omega
      simp [this]
  rw [raHandle_lbtFailure_twoStep cfg ctx s hp ht hr]
  unfold onFailure ctrIncrement
  by_cases h1 : s.v.preambleTransmissionCounter = s.v.transMax
  · have h2 : ¬ (s.trig = .siRequest ∨ s.onSpCell = false) := fun h => hn ⟨h1, h⟩
    have h3 : s.onSpCell = true := by
      cases h : s.onSpCell
      · exact absurd (Or.inr h) h2
      · rfl
    have h5 : s.trig ≠ .siRequest := fun h => h2 (Or.inl h)
    have := ha { s with
      lastLbtFailure := true
      v := { s.v with preambleTransmissionCounter := s.v.preambleTransmissionCounter + 1 } } ht rfl
      rfl rfl
    rw [← this]
    simp [h1, h3, h5]
  · have := ha { s with
      lastLbtFailure := true
      v := { s.v with preambleTransmissionCounter := s.v.preambleTransmissionCounter + 1 } } ht rfl
      rfl rfl
    rw [← this]
    simp [h1]

/-- On the fall back to 4-step RA after an LBT failure, the variables specific to the Random
Access type are initialized again for 4-step RA before the resources are selected (clause
5.1.3a). -/
@[req "REQ-38321-5.1.3-034"]
theorem onLbtFailure2Step_fallback_initializes (cfg : RaConfig) (s : RaState) (m : Nat)
    (hr : cfg.lbtFailureRecovery = false) (h2 : s.v.raType = .twoStep)
    (hm : s.v.msgATransMaxApplied = some m) (hc : s.v.preambleTransmissionCounter = m)
    (hn : ¬ (s.v.preambleTransmissionCounter = s.v.transMax ∧
      (s.trig = .siRequest ∨ s.onSpCell = false))) :
    let c := cfg.forSet s.v.setId
    let v : RaVars :=
      { s.v with preambleTransmissionCounter := s.v.preambleTransmissionCounter + 1 }
    (onLbtFailure2Step cfg s).1 =
      (startSelection c
        { s with
          v := initTypeVars c
            { v with raType := .fourStep, msgAPowerRampingStep := v.powerRampingStep }
            s.trig true c.bfrParams.isSome (raDedicatedInit s.trig s.init.ltmRecovery)
          switched := true
          msg3Empty := false
          msgAEmpty := true
          firstMsgADone := false }).1 :=
  (onLbtFailure2Step_falls_back cfg s m hr h2 hm hc hn).1

/-- After that initialization the resource selection procedure of clause 5.1.2 (4-step RA) is
performed (clause 5.1.3a). -/
@[req "REQ-38321-5.1.3-038"]
theorem onLbtFailure2Step_fallback_selects (cfg : RaConfig) (s : RaState) (m : Nat)
    (hr : cfg.lbtFailureRecovery = false) (h2 : s.v.raType = .twoStep)
    (hm : s.v.msgATransMaxApplied = some m) (hc : s.v.preambleTransmissionCounter = m)
    (hn : ¬ (s.v.preambleTransmissionCounter = s.v.transMax ∧
      (s.trig = .siRequest ∨ s.onSpCell = false))) :
    let c := cfg.forSet s.v.setId
    let v : RaVars :=
      { s.v with preambleTransmissionCounter := s.v.preambleTransmissionCounter + 1 }
    let s1 : RaState :=
      { s with
        v := initTypeVars c
          { v with raType := .fourStep, msgAPowerRampingStep := v.powerRampingStep }
          s.trig true c.bfrParams.isSome (raDedicatedInit s.trig s.init.ltmRecovery)
        switched := true
        msg3Empty := false
        msgAEmpty := true
        firstMsgADone := false }
    (onLbtFailure2Step cfg s).1 = (startSelection4Step (c.forSet s1.v.setId) s1).1 := by
  intro c v s1
  have h4 : s1.v.raType = .fourStep := initTypeVars_raType4_sw _ _ _ _ _ _ rfl
  refine (onLbtFailure2Step_fallback_initializes cfg s m hr h2 hm hc hn).trans ?_
  show (startSelection c s1).1 = _
  simp only [startSelection, h4]

end FiveGLean.TS38321
