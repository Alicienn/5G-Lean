/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.RaProcedure

/-!
# TS 38.321 clause 5.1.5: Contention Resolution failures and the switch of RO type

A Contention Resolution is not successful on a PDCCH reception or on the expiry of the timer.
These statements give each action for both paths, and spell out what an RO type switch selects
and initializes.
-/

namespace FiveGLean.TS38321

open FiveGLean.Core

/-! ## Contention Resolution not successful -/

/-- A Contention Resolution that is not successful, on a PDCCH reception or on the expiry of
the timer, flushes the HARQ buffer of the Msg3 MAC PDU (clause 5.1.5). -/
@[req "REQ-38321-5.1.5-026"]
theorem crFailure_flushes (cfg : RaConfig) (s : RaState) (decoded : Bool)
    (hp : s.phase = .awaitContentionResolution)
    (hn : (s.facts.ntn && s.facts.msg3RetxGrantReceived) = false) :
    RaOutput.flushHarqMsg3 ∈ (onCrFailurePdcch cfg s decoded).2.2 ∧
      RaOutput.flushHarqMsg3 ∈ (onCrExpiry cfg s).2.2 := by
  constructor
  · simp [onCrFailurePdcch]
  · simp [onCrExpiry, hp, hn, crExpiryOutputs]

/-- On both paths `PREAMBLE_TRANSMISSION_COUNTER` is incremented by 1; the procedure then ends
or goes on from that state (clause 5.1.5). -/
@[req "REQ-38321-5.1.5-027"]
theorem crFailure_counter (cfg : RaConfig) (s : RaState) (decoded : Bool)
    (hp : s.phase = .awaitContentionResolution)
    (hn : (s.facts.ntn && s.facts.msg3RetxGrantReceived) = false) :
    let n := s.v.preambleTransmissionCounter + 1
    let s1 : RaState :=
      { s with v := { s.v with tempCRnti := none, preambleTransmissionCounter := n } }
    let next :=
      if n = s.v.transMax + 1 ∧ (s.trig == .siRequest || !s.onSpCell) = true then complete s1 false
      else afterFailure cfg s1 true
    (onCrFailurePdcch cfg s decoded).1 = next.1 ∧ (onCrExpiry cfg s).1 = next.1 := by
  intro n s1 next
  have h : (onFailure cfg { s with v := { s.v with tempCRnti := none } } false true).1 =
      next.1 := by
    by_cases h1 : s.v.preambleTransmissionCounter = s.v.transMax <;>
      by_cases h2 : s.trig = .siRequest <;> cases h3 : s.onSpCell <;>
      simp [onFailure, ctrIncrement, next, s1, n, h1, h2, h3]
  have e1 : (onCrFailurePdcch cfg s decoded).1 =
      (onFailure cfg { s with v := { s.v with tempCRnti := none } } false true).1 := rfl
  have e2 : (onCrExpiry cfg s).1 =
      (onFailure cfg { s with v := { s.v with tempCRnti := none } } false true).1 := by
    unfold onCrExpiry
    rw [ite_eq_left (by simp [hp, hn])]
  exact ⟨e1.trans h, e2.trans h⟩

/-- On the SpCell, a counter reaching `preambleTransMax + 1` on either path indicates a Random
Access problem (clause 5.1.5). -/
@[req "REQ-38321-5.1.5-028"]
theorem crFailure_problem (cfg : RaConfig) (s : RaState) (decoded : Bool)
    (hp : s.phase = .awaitContentionResolution)
    (hn : (s.facts.ntn && s.facts.msg3RetxGrantReceived) = false) (hs : s.onSpCell = true)
    (hm : s.v.preambleTransmissionCounter = s.v.transMax) :
    RaOutput.raProblem ∈ (onCrFailurePdcch cfg s decoded).2.2 ∧
      RaOutput.raProblem ∈ (onCrExpiry cfg s).2.2 := by
  have h : RaOutput.raProblem ∈
      (onFailure cfg { s with v := { s.v with tempCRnti := none } } false true).2.2 := by
    by_cases ht : s.trig = .siRequest <;> simp [onFailure, ctrIncrement, hs, hm, ht]
  have e1 : (onCrFailurePdcch cfg s decoded).2.2 =
      [.discardTempCRnti, .contentionResolutionFailure, .flushHarqMsg3] ++
        (if decoded then [.discardDecodedPdu] else []) ++
        (onFailure cfg { s with v := { s.v with tempCRnti := none } } false true).2.2 := rfl
  have e2 : (onCrExpiry cfg s).2.2 =
      crExpiryOutputs ++
        (onFailure cfg { s with v := { s.v with tempCRnti := none } } false true).2.2 := by
    unfold onCrExpiry
    rw [ite_eq_left (by simp [hp, hn])]
  rw [e1, e2]
  exact ⟨List.mem_append_right _ h, List.mem_append_right _ h⟩

/-- For an SI request, a counter reaching `preambleTransMax + 1` on either path ends the
procedure unsuccessfully (clause 5.1.5). -/
@[req "REQ-38321-5.1.5-029"]
theorem crFailure_siRequest (cfg : RaConfig) (s : RaState) (decoded : Bool)
    (hp : s.phase = .awaitContentionResolution)
    (hn : (s.facts.ntn && s.facts.msg3RetxGrantReceived) = false) (ht : s.trig = .siRequest)
    (hm : s.v.preambleTransmissionCounter = s.v.transMax) :
    (onCrFailurePdcch cfg s decoded).1.phase = .done false ∧
      (onCrExpiry cfg s).1.phase = .done false := by
  obtain ⟨h1, h2⟩ := crFailure_counter cfg s decoded hp hn
  rw [h1, h2]
  simp [hm, ht, complete]

/-- With the CCCH SDU in Msg3, a PDCCH addressed to the Temporary C-RNTI whose PDSCH is wider
than an eRedCap UE can receive or process: the Contention Resolution is not successful (clause
5.1.5). -/
@[req "REQ-38321-5.1.5-021"]
theorem onCrPdcch_tooWide_unsuccessful (cfg : RaConfig) (s : RaState) (p : CrPdcchInfo)
    (hc : s.cRntiCeIncluded = false) (hi : s.facts.ccchInitiated = true)
    (ht : p.addressedToTempCRnti = true) (hd : p.macPduDecoded = false)
    (hw : p.pdschTooWide = true) :
    RaOutput.contentionResolutionFailure ∈ (onCrPdcch cfg s p).2.2 := by
  simp [onCrPdcch, crDecide, crDecideCcch, crDecideCcchTooWide, onCrFailurePdcch, hc, hi, ht,
    hd, hw]

/-! ## Contention Resolution not successful with RA type 2-step -/

private theorem applyPrio4_raType (src : RaPrioSources) (v : RaVars) (a b : Bool) :
    (applyPrio4 src v a b).raType = v.raType := by
  unfold applyPrio4 prio4Bfr prio4Dedicated prio4BothSlicing prio4BothAi prio4SlicingOnly
    prio4AiOnly
  cases src.bfr <;> cases src.dedicated <;> cases src.slicing <;> cases src.accessIdentity <;>
    cases a <;> cases b <;> cases src.enableSlicing <;> rfl

private theorem fallbackVars_raType (cfg : RaConfig) (s : RaState) :
    (fallbackVars cfg s).raType = .fourStep := by
  unfold fallbackVars
  simp only [initTypeVars, applyPrio4_raType, ite_true]
  unfold initFourStepBfr initFourStepBase
  split <;> rfl

private theorem startSelection4Step_raType (cfg : RaConfig) (s : RaState) :
    (startSelection4Step cfg s).1.v.raType = s.v.raType := by
  unfold startSelection4Step
  dsimp only
  split
  · rfl
  · unfold transmit4Step
    dsimp only
    split <;> rfl

private theorem fallbackTo4Step_raType (cfg : RaConfig) (s : RaState) :
    (fallbackTo4Step cfg s).1.v.raType = .fourStep := by
  have h := fallbackVars_raType cfg s
  unfold fallbackTo4Step startSelection
  dsimp only
  rw [h]
  dsimp only
  rw [startSelection4Step_raType]
  exact h

/-- When the Contention Resolution of a 2-step RA procedure is not successful, on a PDCCH
reception or on the expiry of the timer, the procedure is not completed and `msgA-TransMax` is
applied and reached, `RA_TYPE` is set to `4-stepRA` (clause 5.1.5). -/
@[req "REQ-38321-5.1.5-047"]
theorem crFailure_raType_fourStep (cfg : RaConfig) (s : RaState) (decoded : Bool) (m : Nat)
    (hp : s.phase = .awaitContentionResolution)
    (hn : (s.facts.ntn && s.facts.msg3RetxGrantReceived) = false)
    (ht : s.v.raType = .twoStep) (hm : s.v.msgATransMaxApplied = some m)
    (hc : s.v.preambleTransmissionCounter = m)
    (hgo : ¬ (s.v.preambleTransmissionCounter = s.v.transMax ∧
      (s.trig = .siRequest ∨ s.onSpCell = false))) :
    (onCrFailurePdcch cfg s decoded).1.v.raType = .fourStep ∧
      (onCrExpiry cfg s).1.v.raType = .fourStep := by
  obtain ⟨h1, h2⟩ := crFailure_counter cfg s decoded hp hn
  have hsw : ∀ t : RaState, t.v.raType = .twoStep → switchSets cfg t = t := by
    intro t h
    unfold switchSets
    dsimp only
    split
    · rfl
    · simp [h]
  have hend : ¬ (s.v.preambleTransmissionCounter + 1 = s.v.transMax + 1 ∧
      (s.trig == .siRequest || !s.onSpCell) = true) := by
    intro h
    exact hgo ⟨by omega, by simpa using h.2⟩
  rw [h1, h2, ite_eq_right hend]
  unfold afterFailure
  rw [hsw _ (by exact ht),
    afterFailureCore_fallback _ _ _ m (by exact ht) (by exact hm) (by simp [hc])]
  exact ⟨fallbackTo4Step_raType _ _, fallbackTo4Step_raType _ _⟩

/-! ## Switch of RO type -/

private theorem applyPrio4_roType (src : RaPrioSources) (v : RaVars) (a b : Bool) :
    (applyPrio4 src v a b).roType = v.roType := by
  unfold applyPrio4 prio4Bfr prio4Dedicated prio4BothSlicing prio4BothAi prio4SlicingOnly
    prio4AiOnly
  cases src.bfr <;> cases src.dedicated <;> cases src.slicing <;> cases src.accessIdentity <;>
    cases a <;> cases b <;> cases src.enableSlicing <;> rfl

private theorem initTypeVars_roType4 (cfg : RaConfig) (v : RaVars) (trig : RaTrigger)
    (b d : Bool) (ht : v.raType = .fourStep) :
    (initTypeVars cfg v trig false b d).roType = v.roType := by
  simp only [initTypeVars, ht, applyPrio4_roType, Bool.false_eq_true, ite_false]
  unfold initFourStepBfr initFourStepBase
  split <;> rfl

private theorem initTypeVars_setId4 (cfg : RaConfig) (v : RaVars) (trig : RaTrigger)
    (b d : Bool) (ht : v.raType = .fourStep) :
    (initTypeVars cfg v trig false b d).setId = v.setId := by
  have applyPrio4_setId : ∀ (src : RaPrioSources) (w : RaVars) (x y : Bool),
      (applyPrio4 src w x y).setId = w.setId := by
    intro src w x y
    unfold applyPrio4 prio4Bfr prio4Dedicated prio4BothSlicing prio4BothAi prio4SlicingOnly
      prio4AiOnly
    cases src.bfr <;> cases src.dedicated <;> cases src.slicing <;> cases src.accessIdentity <;>
      cases x <;> cases y <;> cases src.enableSlicing <;> rfl
  simp only [initTypeVars, ht, applyPrio4_setId, Bool.false_eq_true, ite_false]
  unfold initFourStepBfr initFourStepBase
  split <;> rfl

private theorem lowestRep_foldl (l : List RaSet) (acc : Option RaSet) (n : RaSet)
    (h : l.foldl (fun acc s => match acc with
      | none => some s
      | some a => if s.repNum < a.repNum then some s else acc) acc = some n) :
    (n ∈ l ∨ acc = some n) ∧ (∀ m ∈ l, n.repNum ≤ m.repNum) ∧
      (∀ a, acc = some a → n.repNum ≤ a.repNum) := by
  induction l generalizing acc with
  | nil => simp_all
  | cons x r ih =>
    rw [List.foldl_cons] at h
    obtain ⟨hmem, hmin, hacc⟩ := ih _ h
    cases acc with
    | none =>
      have hx := hacc x rfl
      refine ⟨Or.inl ?_, fun m hm => ?_, fun a ha => by simp at ha⟩
      · rcases hmem with h1 | h1
        · exact List.mem_cons_of_mem _ h1
        · simp only [Option.some.injEq] at h1; exact h1 ▸ List.mem_cons_self
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact hx
        · exact hmin m hm
    | some a =>
      by_cases hlt : x.repNum < a.repNum
      · simp only [hlt, ite_true] at hmem hacc
        have hx := hacc x rfl
        refine ⟨Or.inl ?_, fun m hm => ?_, fun a' ha => ?_⟩
        · rcases hmem with h1 | h1
          · exact List.mem_cons_of_mem _ h1
          · simp only [Option.some.injEq] at h1; exact h1 ▸ List.mem_cons_self
        · rcases List.mem_cons.mp hm with rfl | hm
          · exact hx
          · exact hmin m hm
        · simp only [Option.some.injEq] at ha; subst ha; omega
      · simp only [hlt, ite_false] at hmem hacc
        have ha := hacc a rfl
        refine ⟨?_, fun m hm => ?_, fun a' ha' => ?_⟩
        · rcases hmem with h1 | h1
          · exact Or.inl (List.mem_cons_of_mem _ h1)
          · exact Or.inr h1
        · rcases List.mem_cons.mp hm with rfl | hm
          · omega
          · exact hmin m hm
        · simp only [Option.some.injEq] at ha'; subst ha'; exact ha

private theorem lowestRep_min (l : List RaSet) (n : RaSet) (h : lowestRep l = some n) :
    n ∈ l ∧ ∀ m ∈ l, n.repNum ≤ m.repNum := by
  obtain ⟨hmem, hmin, _⟩ := lowestRep_foldl l none n h
  exact ⟨hmem.resolve_right (by simp), hmin⟩

private theorem lowestRep_isSome (l : List RaSet) (h : l ≠ []) : ∃ n, lowestRep l = some n := by
  have aux : ∀ (r : List RaSet) (a : RaSet), ∃ n, r.foldl (fun acc s => match acc with
      | none => some s
      | some a => if s.repNum < a.repNum then some s else acc) (some a) = some n := by
    intro r
    induction r with
    | nil => exact fun a => ⟨a, rfl⟩
    | cons x r ih =>
      intro a
      rw [List.foldl_cons]
      by_cases hlt : x.repNum < a.repNum
      · simpa [hlt] using ih x
      · simpa [hlt] using ih a
  cases l with
  | nil => exact absurd rfl h
  | cons x r => exact aux r x

/-- The set that an RO type switch selects: one of the candidates, with the lowest Msg1
repetition number at least that of the current set when repeating. -/
private theorem roSwitch_pick (m counter : Nat) (ro target : RoType) (cur : RaSet)
    (avail : List RaSet) (withRep : Bool)
    (ht : target = match ro with | .first => .second | .second => .first)
    (hc : counter = m + 1) (hne : switchCandidates cur avail target withRep ≠ []) :
    ∃ n ∈ switchCandidates cur avail target withRep,
      roSwitch (some m) counter ro false cur avail withRep =
          some { newRo := target, newSet := n } ∧
        (withRep = true →
          ∀ x ∈ switchCandidates cur avail target withRep, n.repNum ≤ x.repNum) := by
  subst ht
  cases ro <;> cases withRep with
  | true =>
    obtain ⟨n, hn⟩ := lowestRep_isSome _ hne
    obtain ⟨hmem, hmin⟩ := lowestRep_min _ n hn
    refine ⟨n, hmem, ?_, fun _ => hmin⟩
    simp [roSwitch, hc, hn]
  | false =>
    obtain ⟨n, r, hn⟩ := List.exists_cons_of_ne_nil hne
    refine ⟨n, by rw [hn]; exact List.mem_cons_self, ?_, fun h => by simp at h⟩
    simp [roSwitch, hc, hn]

private theorem switchSets_after (cfg : RaConfig) (s : RaState) (c : RaSet) (sw : RoSwitch)
    (ht : s.v.raType = .fourStep)
    (hc : (s.v.setId.bind fun i => cfg.sets.find? (·.id == i)) = some c)
    (h : roSwitch cfg.preambleTransMaxRoType s.v.preambleTransmissionCounter s.v.roType
      s.cfraProvided c (availableSets (featureCtxOf s.trig s.init.setSel s.v.roType) cfg.sets)
      s.v.msg1Rep.applicable = some sw)
    (hrep : cfg.preambleTransMaxMsg1Repetition = none) :
    (switchSets cfg s).v = applyRoSwitch cfg s.v sw s.trig cfg.bfrParams.isSome
      (raDedicatedInit s.trig s.init.ltmRecovery) := by
  unfold switchSets
  simp only [hc, ht, h, hrep, repSwitch, bne_self_eq_false, Bool.false_eq_true, ite_false]

private theorem applyRoSwitch_target (cfg : RaConfig) (v : RaVars) (sw : RoSwitch)
    (trig : RaTrigger) (b d : Bool) (ht : v.raType = .fourStep) :
    (applyRoSwitch cfg v sw trig b d).roType = sw.newRo ∧
      (applyRoSwitch cfg v sw trig b d).setId = some sw.newSet.id := by
  unfold applyRoSwitch applyRoSwitchToFirst applyRoSwitchToSecond
  cases h : sw.newRo <;> dsimp only <;> split <;> first
    | exact ⟨rfl, rfl⟩
    | exact ⟨initTypeVars_roType4 _ _ _ _ _ ht, initTypeVars_setId4 _ _ _ _ _ ht⟩

/-- Switch from 2nd-RO: with `preambleTransMaxRO-Type` applied, no contention-free resources
provided, the counter at `preambleTransMaxRO-Type + 1` and a candidate set for the first PRACH
occasions, `RO_TYPE` becomes 1st-RO and the set selected is a candidate (same feature
combination, and when repeating the lowest repetition number not below the current one, hence
the same one if available) (clause 5.1.5). -/
@[req "REQ-38321-5.1.5-030" "REQ-38321-5.1.5-031"]
theorem switchSets_toFirst (cfg : RaConfig) (s : RaState) (c : RaSet) (m : Nat)
    (ht : s.v.raType = .fourStep)
    (hc : (s.v.setId.bind fun i => cfg.sets.find? (·.id == i)) = some c)
    (hro : s.v.roType = .second) (hm : cfg.preambleTransMaxRoType = some m)
    (hcf : s.cfraProvided = false) (hn : s.v.preambleTransmissionCounter = m + 1)
    (hrep : cfg.preambleTransMaxMsg1Repetition = none)
    (hne : switchCandidates c
      (availableSets (featureCtxOf s.trig s.init.setSel s.v.roType) cfg.sets) .first
      s.v.msg1Rep.applicable ≠ []) :
    let cands := switchCandidates c
      (availableSets (featureCtxOf s.trig s.init.setSel s.v.roType) cfg.sets) .first
      s.v.msg1Rep.applicable
    (switchSets cfg s).v.roType = .first ∧
      ∃ n ∈ cands, (switchSets cfg s).v.setId = some n.id ∧
        (s.v.msg1Rep.applicable = true → ∀ x ∈ cands, n.repNum ≤ x.repNum) := by
  intro cands
  obtain ⟨n, hmem, hsw, hmin⟩ := roSwitch_pick m s.v.preambleTransmissionCounter s.v.roType
    .first c _ s.v.msg1Rep.applicable (by rw [hro]) hn hne
  have h := switchSets_after cfg s c _ ht hc (by rw [hm, hcf]; exact hsw) hrep
  have h2 := applyRoSwitch_target cfg s.v { newRo := .first, newSet := n } s.trig
    cfg.bfrParams.isSome (raDedicatedInit s.trig s.init.ltmRecovery) ht
  rw [h]
  exact ⟨h2.1, n, hmem, h2.2, hmin⟩

/-- Switch from 1st-RO to 2nd-RO, under the same conditions for the second PRACH occasions
(clause 5.1.5). -/
@[req "REQ-38321-5.1.5-036" "REQ-38321-5.1.5-037"]
theorem switchSets_toSecond (cfg : RaConfig) (s : RaState) (c : RaSet) (m : Nat)
    (ht : s.v.raType = .fourStep)
    (hc : (s.v.setId.bind fun i => cfg.sets.find? (·.id == i)) = some c)
    (hro : s.v.roType = .first) (hm : cfg.preambleTransMaxRoType = some m)
    (hcf : s.cfraProvided = false) (hn : s.v.preambleTransmissionCounter = m + 1)
    (hrep : cfg.preambleTransMaxMsg1Repetition = none)
    (hne : switchCandidates c
      (availableSets (featureCtxOf s.trig s.init.setSel s.v.roType) cfg.sets) .second
      s.v.msg1Rep.applicable ≠ []) :
    let cands := switchCandidates c
      (availableSets (featureCtxOf s.trig s.init.setSel s.v.roType) cfg.sets) .second
      s.v.msg1Rep.applicable
    (switchSets cfg s).v.roType = .second ∧
      ∃ n ∈ cands, (switchSets cfg s).v.setId = some n.id ∧
        (s.v.msg1Rep.applicable = true → ∀ x ∈ cands, n.repNum ≤ x.repNum) := by
  intro cands
  obtain ⟨n, hmem, hsw, hmin⟩ := roSwitch_pick m s.v.preambleTransmissionCounter s.v.roType
    .second c _ s.v.msg1Rep.applicable (by rw [hro]) hn hne
  have h := switchSets_after cfg s c _ ht hc (by rw [hm, hcf]; exact hsw) hrep
  have h2 := applyRoSwitch_target cfg s.v { newRo := .second, newSet := n } s.trig
    cfg.bfrParams.isSome (raDedicatedInit s.trig s.init.ltmRecovery) ht
  rw [h]
  exact ⟨h2.1, n, hmem, h2.2, hmin⟩

/-- An RO type switch with `sbfd-RACH-DualConfig` initializes the variables again from the
configuration of the selected set (`forSet`), with that set and its preamble partition
(clause 5.1.5). -/
@[req "REQ-38321-5.1.5-033" "REQ-38321-5.1.5-039"]
theorem switchSets_roSwitch_initializes (cfg : RaConfig) (s : RaState) (c : RaSet)
    (sw : RoSwitch) (ht : s.v.raType = .fourStep)
    (hc : (s.v.setId.bind fun i => cfg.sets.find? (·.id == i)) = some c)
    (h : roSwitch cfg.preambleTransMaxRoType s.v.preambleTransmissionCounter s.v.roType
      s.cfraProvided c (availableSets (featureCtxOf s.trig s.init.setSel s.v.roType) cfg.sets)
      s.v.msg1Rep.applicable = some sw)
    (hrep : cfg.preambleTransMaxMsg1Repetition = none) (hd : cfg.sbfdDualConfigured = true) :
    let w := initTypeVars (cfg.forSet (some sw.newSet.id))
      { s.v with roType := sw.newRo, setId := some sw.newSet.id } s.trig false
      cfg.bfrParams.isSome (raDedicatedInit s.trig s.init.ltmRecovery)
    (switchSets cfg s).v =
      { w with
        partition := ((cfg.setParams.lookup sw.newSet.id).map (·.partition)).getD s.v.partition
        previousRoTypePowerRampingStep := s.v.powerRampingStep
        powerOffsetRoType := ((s.v.powerRampingCounter : Int) - 1) *
          (s.v.powerRampingStep - w.powerRampingStep) } := by
  intro w
  rw [switchSets_after cfg s c sw ht hc h hrep]
  unfold applyRoSwitch applyRoSwitchToFirst applyRoSwitchToSecond
  cases hr : sw.newRo <;> simp [hd, w, hr]

end FiveGLean.TS38321
