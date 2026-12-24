/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.Reception

/-!
# TS 38.331 clause 5.3.5.3: invariants of the dedicated configuration

The reception procedure keeps the dedicated configuration consistent: logical
channel identities are unique in each cell group, a QoS flow is mapped to at
most one DRB, every measurement identity refers to a configured object and
reporting configuration, conditional reconfiguration identities are unique and
the BAP entity exists exactly while some cell group configures it. The only
requirement on the message is the one that clause 5.5.2.3 puts on the network:
an added measurement identity names a configured object and reporting
configuration.
-/

namespace FiveGLean.TS38331.Reception

/-- The consistency of the dedicated configuration. -/
structure WellFormed (d : Config) : Prop where
  mcg : CellGroup.LcidsUnique d.mcg
  scg : CellGroup.LcidsUnique d.scg
  flows : Rbc.FlowsUnique d.bearers.drbs
  meas : d.meas.Wf
  scgMeas : d.scgMeas.Wf
  cond : Conditional.IdsUnique d.cond
  scgCond : Conditional.IdsUnique d.scgCond
  bap : Bap.Consistent d.bap

theorem wellFormed_default : WellFormed {} :=
  { mcg := by simp [CellGroup.LcidsUnique]
    scg := by simp [CellGroup.LcidsUnique]
    flows := fun d1 h1 => by simp at h1
    meas := MeasCfg.wf_empty
    scgMeas := MeasCfg.wf_empty
    cond := by simp [Conditional.IdsUnique]
    scgCond := by simp [Conditional.IdsUnique]
    bap := by simp [Bap.Consistent] }

/-! ## Cell groups keep the logical channel identities unique -/

private theorem andThen_unique (s : CellGroup.Step) (f : CellGroup.Group → CellGroup.Step)
    (hf : ∀ g, CellGroup.LcidsUnique g → CellGroup.LcidsUnique (f g).1)
    (h : CellGroup.LcidsUnique s.1) : CellGroup.LcidsUnique (andThen s f).1 :=
  hf _ h

private theorem foldGroup_unique {α : Type} (f : CellGroup.Group → α → CellGroup.Step)
    (hf : ∀ g a, CellGroup.LcidsUnique g → CellGroup.LcidsUnique (f g a).1) (l : List α)
    (s : CellGroup.Step) (h : CellGroup.LcidsUnique s.1) :
    CellGroup.LcidsUnique (foldGroup f l s).1 := by
  induction l generalizing s with
  | nil => exact h
  | cons a l ih => exact ih _ (hf _ _ h)

private theorem same_bearers {g g' : CellGroup.Group} (h : g'.bearers = g.bearers)
    (hg : CellGroup.LcidsUnique g) : CellGroup.LcidsUnique g' := by
  unfold CellGroup.LcidsUnique at *
  rw [h]
  exact hg

/-- Reception of a `CellGroupConfig` keeps the logical channel identities
unique. -/
theorem cellGroup_unique (c : CellGroup.Ctx) (ie : CellGroupIe) (g : CellGroup.Group)
    (h : CellGroup.LcidsUnique g) : CellGroup.LcidsUnique (cellGroup c ie g).1 := by
  have keep : ∀ (f : CellGroup.Group → CellGroup.Step), (∀ x, (f x).1.bearers = x.bearers) →
      ∀ x, CellGroup.LcidsUnique x → CellGroup.LcidsUnique (f x).1 :=
    fun f hf x hx => same_bearers (hf x) hx
  unfold cellGroup
  dsimp only
  have h0 : CellGroup.LcidsUnique (match ie.sync with
      | some m => CellGroup.reconfigWithSync c m g
      | none => (g, [])).1 := by
    split
    · refine same_bearers ?_ h
      unfold CellGroup.reconfigWithSync CellGroup.syncDeactivate
      split
      · rfl
      · simp only
        split <;> rfl
    · exact h
  have h2 := foldGroup_unique (CellGroup.addModRlc c)
    (fun x a hx => CellGroup.addModRlc_unique c x a hx) ie.rlcAddMod _
    (andThen_unique _ (CellGroup.releaseRlcBearers ie.rlcRelease)
      (fun x hx => CellGroup.releaseRlcBearers_unique _ x hx) h0)
  have h3 : CellGroup.LcidsUnique (match ie.mac with
      | some m => andThen (foldGroup (CellGroup.addModRlc c) ie.rlcAddMod
          (andThen (match ie.sync with
            | some m => CellGroup.reconfigWithSync c m g
            | none => (g, [])) (CellGroup.releaseRlcBearers ie.rlcRelease)))
          (CellGroup.macCellGroup c m)
      | none => foldGroup (CellGroup.addModRlc c) ie.rlcAddMod
          (andThen (match ie.sync with
            | some m => CellGroup.reconfigWithSync c m g
            | none => (g, [])) (CellGroup.releaseRlcBearers ie.rlcRelease))).1 := by
    split
    · exact andThen_unique _ _ (keep _ (fun _ => rfl)) h2
    · exact h2
  have h4 := andThen_unique _ (CellGroup.releaseSCells ie.sCellRelease) (keep _ (fun _ => rfl)) h3
  have h5 : CellGroup.LcidsUnique (match ie.spCell with
      | some sp => ((andThen (match ie.mac with
          | some m => andThen (foldGroup (CellGroup.addModRlc c) ie.rlcAddMod
              (andThen (match ie.sync with
                | some m => CellGroup.reconfigWithSync c m g
                | none => (g, [])) (CellGroup.releaseRlcBearers ie.rlcRelease)))
              (CellGroup.macCellGroup c m)
          | none => foldGroup (CellGroup.addModRlc c) ie.rlcAddMod
              (andThen (match ie.sync with
                | some m => CellGroup.reconfigWithSync c m g
                | none => (g, [])) (CellGroup.releaseRlcBearers ie.rlcRelease)))
          (CellGroup.releaseSCells ie.sCellRelease)).1, (andThen (match ie.mac with
          | some m => andThen (foldGroup (CellGroup.addModRlc c) ie.rlcAddMod
              (andThen (match ie.sync with
                | some m => CellGroup.reconfigWithSync c m g
                | none => (g, [])) (CellGroup.releaseRlcBearers ie.rlcRelease)))
              (CellGroup.macCellGroup c m)
          | none => foldGroup (CellGroup.addModRlc c) ie.rlcAddMod
              (andThen (match ie.sync with
                | some m => CellGroup.reconfigWithSync c m g
                | none => (g, [])) (CellGroup.releaseRlcBearers ie.rlcRelease)))
          (CellGroup.releaseSCells ie.sCellRelease)).2 ++ CellGroup.spCell c sp)
      | none => andThen (match ie.mac with
          | some m => andThen (foldGroup (CellGroup.addModRlc c) ie.rlcAddMod
              (andThen (match ie.sync with
                | some m => CellGroup.reconfigWithSync c m g
                | none => (g, [])) (CellGroup.releaseRlcBearers ie.rlcRelease)))
              (CellGroup.macCellGroup c m)
          | none => foldGroup (CellGroup.addModRlc c) ie.rlcAddMod
              (andThen (match ie.sync with
                | some m => CellGroup.reconfigWithSync c m g
                | none => (g, [])) (CellGroup.releaseRlcBearers ie.rlcRelease)))
          (CellGroup.releaseSCells ie.sCellRelease)).1 := by
    split <;> exact h4
  have h6 := foldGroup_unique (CellGroup.addModSCell ie.sync.isSome)
    (fun x a hx => by
      unfold CellGroup.addModSCell
      split
      · exact same_bearers rfl hx
      · exact same_bearers rfl hx) ie.sCellAddMod _ h5
  have h7 := andThen_unique _ (CellGroup.releaseBhChannels ie.bhRelease) (keep _ (fun _ => rfl)) h6
  have h8 := foldGroup_unique (fun x (e : Nat × Bool) => CellGroup.modifyBhChannel x e.1 e.2)
    (fun x a hx => by
      unfold CellGroup.modifyBhChannel
      split
      · exact hx
      · exact same_bearers rfl hx) ie.bhAddMod _ h7
  have h9 := andThen_unique _ (CellGroup.releaseRelayChannels ie.relayRelease)
    (keep _ (fun _ => rfl)) h8
  have h10 := foldGroup_unique (fun x (e : Nat × Bool) => CellGroup.modifyRelayChannel x e.1 e.2)
    (fun x a hx => by
      unfold CellGroup.modifyRelayChannel
      split
      · exact hx
      · exact same_bearers rfl hx) ie.relayAddMod _ h9
  split
  · refine andThen_unique _ _ (fun x hx => ?_) h10
    unfold CellGroup.ncrConfig
    split <;> exact same_bearers rfl hx
  · exact h10

/-! ## Measurement identities keep naming configured entries -/

/-- The object and reporting configuration lists after the removals, the
additions and the quantity configuration, before the identities are changed. -/
def configuredEntries (c : Ctx) (ie : MeasIe) (s : MeasCfg.VarMeas) : MeasCfg.VarMeas :=
  let s1 := MeasCfg.removeObjects s ie.objectRemove
  let s2 := ie.objectAddMod.foldl (MeasCfg.addModObject c.delayKept) s1
  let s3 := MeasCfg.removeReports s2 ie.reportRemove
  let s4 := ie.reportAddMod.foldl MeasCfg.addModReport s3
  let s5 := MeasCfg.applyIncludedQuantity s4 ie.quantity
  MeasCfg.removeMeasIds s5 ie.measIdRemove

/-- What clause 5.5.2.3 requires of the network: each added identity names an
object and a reporting configuration that are configured. -/
def MeasIe.Refers (c : Ctx) (ie : MeasIe) (s : MeasCfg.VarMeas) : Prop :=
  ∀ m ∈ ie.measIdAddMod, (∃ o ∈ (configuredEntries c ie s).objects, o.id = m.obj) ∧
    ∃ r ∈ (configuredEntries c ie s).reports, r.id = m.report

private theorem addModMeasId_lists (u : MeasCfg.TimerUe) (s : MeasCfg.VarMeas)
    (m : MeasCfg.MeasId) : (MeasCfg.addModMeasId u s m).objects = s.objects ∧
      (MeasCfg.addModMeasId u s m).reports = s.reports := by
  unfold MeasCfg.addModMeasId
  dsimp only
  split
  · split <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

private theorem addIds_wf (u : MeasCfg.TimerUe) (l : List MeasCfg.MeasId) (s : MeasCfg.VarMeas)
    (h : s.Wf) (hr : ∀ m ∈ l, (∃ o ∈ s.objects, o.id = m.obj) ∧ ∃ r ∈ s.reports, r.id = m.report) :
    (l.foldl (MeasCfg.addModMeasId u) s).Wf := by
  induction l generalizing s with
  | nil => exact h
  | cons a l ih =>
    have ha := hr a (List.mem_cons_self)
    refine ih _ (MeasCfg.wf_addModMeasId u s a h ha.1 ha.2) (fun m hm => ?_)
    rw [(addModMeasId_lists u s a).1, (addModMeasId_lists u s a).2]
    exact hr m (List.mem_cons_of_mem _ hm)

private theorem foldl_wf {α : Type} (f : MeasCfg.VarMeas → α → MeasCfg.VarMeas)
    (hf : ∀ s a, s.Wf → (f s a).Wf) (l : List α) (s : MeasCfg.VarMeas) (h : s.Wf) :
    (l.foldl f s).Wf := by
  induction l generalizing s with
  | nil => exact h
  | cons a l ih => exact ih _ (hf _ _ h)

/-- The measurement configuration procedure keeps `VarMeasConfig` well
formed. -/
theorem measLists_wf (c : Ctx) (ie : MeasIe) (s : MeasCfg.VarMeas) (h : s.Wf)
    (hr : ie.Refers c s) : (measLists c ie s).Wf := by
  have h2 := foldl_wf (MeasCfg.addModObject c.delayKept)
    (fun s a hs => MeasCfg.wf_addModObject c.delayKept s a hs) ie.objectAddMod _
    (MeasCfg.wf_removeObjects s ie.objectRemove h)
  have h4 := foldl_wf MeasCfg.addModReport (fun s a hs => MeasCfg.wf_addModReport s a hs)
    ie.reportAddMod _ (MeasCfg.wf_removeReports _ ie.reportRemove h2)
  have h5 : (MeasCfg.applyIncludedQuantity (ie.reportAddMod.foldl MeasCfg.addModReport
      (MeasCfg.removeReports (ie.objectAddMod.foldl (MeasCfg.addModObject c.delayKept)
        (MeasCfg.removeObjects s ie.objectRemove)) ie.reportRemove)) ie.quantity).Wf := by
    cases ie.quantity with
    | none => exact h4
    | some q =>
      refine ⟨h4.obj, h4.report, fun i hi => ?_, fun t ht => ?_⟩
      · exact h4.entry i (List.mem_filter.mp hi).1
      · exact h4.timer t (List.mem_filter.mp ht).1
  exact addIds_wf c.timerUe ie.measIdAddMod _ (MeasCfg.wf_removeMeasIds _ ie.measIdRemove h5) hr

/-! ## The stages -/

/-- `f` keeps a consistent configuration consistent. -/
def Preserves (f : Stage) : Prop := ∀ d, WellFormed d → WellFormed (f d).1

theorem Preserves.seq {f g : Stage} (hf : Preserves f) (hg : Preserves g) :
    Preserves (f.then g) := fun d h => hg _ (hf d h)

theorem Preserves.opt {α : Type} {x : Option α} {f : α → Stage}
    (hf : ∀ a, x = some a → Preserves (f a)) : Preserves (when_ x f) := by
  intro d h
  cases x with
  | none => exact h
  | some a => exact hf a rfl d h

theorem Preserves.ite {b : Bool} {f g : Stage} (hf : Preserves f) (hg : Preserves g) :
    Preserves (if b then f else g) := by
  cases b
  · exact hg
  · exact hf

theorem preserves_id : Preserves (fun d => (d, [])) := fun _ h => h

private theorem keepSubsequent_unique (v : Conditional.Var) (h : Conditional.IdsUnique v) :
    Conditional.IdsUnique (keepSubsequent v) := Conditional.remove_unique _ v h

private theorem addMods_unique (l : List Conditional.Update) (v : Conditional.Var)
    (h : Conditional.IdsUnique v) : Conditional.IdsUnique (l.foldl Conditional.addMod v) := by
  induction l generalizing v with
  | nil => exact h
  | cons a l ih => exact ih _ (Conditional.addMod_unique v a h)

private theorem addresses_consistent (l : List Bap.Address) (ids : List Nat) (s : Bap.State)
    (h : Bap.Consistent s) : Bap.Consistent (l.foldl Bap.addModAddress (Bap.releaseAddresses ids s)) := by
  have step : ∀ (s : Bap.State) (a : Bap.Address), Bap.Consistent s →
      Bap.Consistent (Bap.addModAddress s a) := by
    intro s a hs
    unfold Bap.addModAddress
    split <;> exact hs
  have : ∀ (l : List Bap.Address) (s : Bap.State), Bap.Consistent s →
      Bap.Consistent (l.foldl Bap.addModAddress s) := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons a l ih => exact fun s hs => ih _ (step s a hs)
  exact this l _ (by unfold Bap.releaseAddresses; exact h)

theorem preserves_radioBearers (c : Ctx) (mk : Bool) (cfg : Rbc.Config) :
    Preserves (radioBearers c mk cfg) := fun _ h =>
  { h with flows := Rbc.apply_flows_unique _ _ cfg _ h.flows }

theorem preserves_masterCellGroup (c : Ctx) (ie : CellGroupIe) :
    Preserves (masterCellGroup c ie) := fun _ h =>
  { h with mcg := cellGroup_unique _ ie _ h.mcg }

theorem preserves_secondaryCellGroup (c : Ctx) (ie : CellGroupIe) :
    Preserves (secondaryCellGroup c ie) := fun _ h =>
  { h with scg := cellGroup_unique _ ie _ h.scg }

theorem preserves_fullConfiguration (c : Ctx) (m : Message) :
    Preserves (fullConfiguration c m) := by
  intro d h
  refine
    { mcg := by simp [fullConfiguration, CellGroup.LcidsUnique]
      scg := by simp [fullConfiguration, CellGroup.LcidsUnique]
      flows := ?_
      meas := MeasCfg.wf_empty
      scgMeas := MeasCfg.wf_empty
      cond := by simp [fullConfiguration, Conditional.IdsUnique]
      scgCond := by simp [fullConfiguration, Conditional.IdsUnique]
      bap := by simp [fullConfiguration, Bap.Consistent] }
  intro x hx
  have none : ∀ y ∈ d.bearers.drbs, y.id ∈ d.bearers.drbs.map (·.id) :=
    fun y hy => List.mem_map_of_mem hy
  simp only [fullConfiguration, Rbc.releaseMrbs, Rbc.releaseDrbs, List.mem_filter,
    decide_eq_true_eq] at hx
  exact absurd (none x hx.1) hx.2

theorem preserves_preamble (c : Ctx) (m : Message) : Preserves (preamble c m) := by
  refine .seq (fun d h => ?_) (.seq (fun d h => ?_) (.seq (fun d h => ?_)
    (.seq (fun d h => ?_) (fun d h => ?_))))
  · unfold conditionalCleanup
    split
    · exact { h with cond := keepSubsequent_unique _ h.cond,
                     scgCond := keepSubsequent_unique _ h.scgCond }
    · exact h
  · unfold dapsBearersOnSourceRelease
    split
    · refine { h with mcg := ?_ }
      have hm := h.mcg
      unfold CellGroup.LcidsUnique at *
      simp only [dapsReleaseBearers, List.map_map]
      exact hm
    · exact h
  · unfold dapsSourceOnSourceRelease
    split <;> exact h
  · unfold stopT348
    split
    · exact { h with }
    · exact h
  · unfold sourceOrFullConfiguration
    split
    · exact h
    · split
      · exact preserves_fullConfiguration c m d h
      · exact h

theorem preserves_mrdcRelease (c : Ctx) : Preserves (mrdcRelease c) := by
  intro d h
  have hscg : CellGroup.LcidsUnique (ScgRelease.mrdcRelease c.mrdc
      { scg := d.scg, scgConfigured := d.scgConfigured,
        scgCondEntries := d.scgCond.entries.map (·.id) }).1.scg := by
    unfold ScgRelease.mrdcRelease
    split
    · have e := (ScgRelease.releaseScg_empties c.mrdc.trigger
        { scg := d.scg, scgConfigured := d.scgConfigured,
          scgCondEntries := d.scgCond.entries.map (·.id) }).1
      unfold CellGroup.LcidsUnique
      simp only [e, List.map_nil, List.nodup_nil]
    · exact h.scg
  have hcond : Conditional.IdsUnique (mrdcRelease c d).1.cond := by
    unfold mrdcRelease
    dsimp only
    split
    · exact Conditional.remove_unique _ _ h.cond
    · exact h.cond
  exact
    { mcg := h.mcg
      scg := hscg
      flows := h.flows
      meas := h.meas
      scgMeas := MeasCfg.wf_empty
      cond := hcond
      scgCond := by simp [mrdcRelease, Conditional.IdsUnique]
      bap := h.bap }

/-- What the network must respect in the measurement configurations of a
message, for the two cell groups. -/
def Message.MeasConsistent (c : Ctx) (m : Message) : Prop :=
  (∀ ie, m.measConfig = some ie → ∀ s : MeasCfg.VarMeas, s.Wf → ie.Refers c s) ∧
  (∀ r scg ie, m.mrdc = some (.setupNr r scg) → scg.measConfig = some ie →
    ∀ s : MeasCfg.VarMeas, s.Wf → ie.Refers c s)

theorem preserves_bearersAndMeasurements (c : Ctx) (m : Message)
    (hm : m.MeasConsistent c) : Preserves (bearersAndMeasurements c m) :=
  .seq (.opt fun _ _ => preserves_radioBearers c _ _)
    (.seq (.opt fun _ _ => preserves_radioBearers c _ _)
      (.opt fun mc e _ h =>
        { h with meas := measLists_wf c mc _ h.meas (hm.1 mc e _ h.meas) }))

theorem preserves_ltmConfigureScg (ie : LtmIe) : Preserves (ltmConfigureScg ie) :=
  fun _ h => { h with }

theorem preserves_ltmReleaseScg : Preserves ltmReleaseScg := fun _ h => { h with }

theorem preserves_ltmConfigure (ie : LtmIe) : Preserves (ltmConfigure ie) :=
  fun _ h => { h with }

theorem preserves_ltmRelease (scg : Bool) : Preserves (ltmRelease scg) := fun _ h => { h with }

theorem preserves_afterKeys (c : Ctx) (m : Message) (hm : m.MeasConsistent c) :
    Preserves (afterKeys c m) := by
  unfold afterKeys
  refine .seq (preserves_bearersAndMeasurements c m hm) ?_
  refine .seq (fun d h => h) ?_
  refine .seq (fun d h => { h with }) ?_
  refine .seq (fun d h => { h with }) ?_
  refine .seq (.opt fun s _ d h => ?_) ?_
  · cases s with
    | setup cfg => exact { h with bap := Bap.setup_consistent _ _ _ }
    | release => exact { h with bap := Bap.release_consistent _ _ h.bap }
  refine .seq (.opt fun ie _ d h => { h with bap := addresses_consistent _ _ _ h.bap }) ?_
  refine .seq (.opt fun ie _ d h => { h with cond := ?_ }) ?_
  · have base := addMods_unique ie.addMod _ (Conditional.remove_unique ie.remove _ h.cond)
    unfold Conditional.IdsUnique at base ⊢
    cases e : ie.referenceConfig <;>
      simpa [conditional, e, Conditional.referenceConfig, Conditional.skCounterLists] using base
  refine .seq (fun d h => { h with }) ?_
  refine .seq (.seq (.opt fun _ _ d h => { h with })
    (.seq (.opt fun _ _ d h => { h with })
      (.seq (.opt fun _ _ d h => { h with }) (.opt fun _ _ d h => { h with })))) ?_
  refine .seq (fun d h => { h with }) ?_
  refine .seq (.opt fun _ _ d h => { h with }) ?_
  refine .seq (fun d h => { h with }) ?_
  refine .seq (.seq (.opt fun _ _ d h => { h with })
    (.seq (.opt fun _ _ d h => { h with })
      (.seq (.opt fun _ _ d h => h) (.opt fun _ _ d h => { h with })))) ?_
  refine .seq (.opt fun x _ => ?_) (.seq (.opt fun x _ => ?_) (.opt fun x _ => ?_))
  · cases x with
    | setup ie => exact preserves_ltmConfigure ie
    | release => exact preserves_ltmRelease false
  · cases x with
    | setup ie =>
      exact .seq (.opt fun _ _ => preserves_ltmConfigureScg _) (fun _ h => { h with })
    | release => exact preserves_ltmReleaseScg
  · cases x
    · exact fun _ h => { h with }
    · exact fun _ h => { h with }

theorem swapSides_wellFormed {d : Config} (h : WellFormed d) : WellFormed (swapSides d) :=
  { mcg := h.mcg, scg := h.scg, flows := h.flows, meas := h.scgMeas, scgMeas := h.meas,
    cond := h.scgCond, scgCond := h.cond, bap := h.bap }

theorem preserves_scgSide {f : Stage} (hf : Preserves f) : Preserves (scgSide f) := by
  intro d h
  have inner := hf _ (swapSides_wellFormed h)
  exact { swapSides_wellFormed inner with }

theorem preserves_nrScg (c : Ctx) (msg : Content)
    (hm : ∀ mc, msg.measConfig = some mc → ∀ s : MeasCfg.VarMeas, s.Wf → mc.Refers c s) :
    Preserves (nrScg c msg) := by
  refine preserves_scgSide (.seq (fun d h => ?_) (.seq (fun d h => ?_)
    (.seq (.opt fun _ _ => preserves_masterCellGroup c _) (.seq (fun _ h => h)
      (.seq (.opt fun _ _ => preserves_secondaryCellGroup c _)
        (preserves_afterKeys c _ ⟨hm, fun _ _ _ e => by cases e⟩))))))
  · unfold conditionalCleanup
    split
    · exact { h with cond := keepSubsequent_unique _ h.cond,
                     scgCond := keepSubsequent_unique _ h.scgCond }
    · exact h
  · unfold stopT348
    split
    · exact { h with }
    · exact h

theorem preserves_secondary (c : Ctx) (x : MrdcIe)
    (hm : ∀ r scg mc, x = .setupNr r scg → scg.measConfig = some mc →
      ∀ s : MeasCfg.VarMeas, s.Wf → mc.Refers c s) : Preserves (secondary c x) := by
  cases x with
  | release => exact preserves_mrdcRelease c
  | setupNr r scg =>
    exact .seq (.ite (preserves_mrdcRelease c) preserves_id)
      (preserves_nrScg c scg (fun mc e => hm r scg mc rfl e))
  | setupEutra r x =>
    exact .seq (.ite (preserves_mrdcRelease c) preserves_id) (fun _ h => h)

/-- Reception of an `RRCReconfiguration` keeps the dedicated configuration
consistent. -/
theorem receive_wellFormed (c : Ctx) (m : Message) (hm : m.MeasConsistent c) (d : Config)
    (h : WellFormed d) : WellFormed (receive c m d).1 := by
  have before : Preserves (beforeBearers c m) := by
    unfold beforeBearers
    refine .seq (preserves_preamble c m) ?_
    refine .seq (.opt fun _ _ => preserves_masterCellGroup c _) ?_
    refine .seq (fun _ h => h) ?_
    refine .seq (.opt fun _ _ => preserves_secondaryCellGroup c _) ?_
    exact .opt fun x e => preserves_secondary c x (fun r scg mc ex em => hm.2 r scg mc (ex ▸ e) em)
  exact Preserves.seq before (preserves_afterKeys c m hm) d h

/-- Over any sequence of reconfigurations, each received with its context, the
dedicated configuration stays consistent. -/
theorem receive_run_wellFormed (l : List (Ctx × Message))
    (hm : ∀ x ∈ l, x.2.MeasConsistent x.1) (d : Config) (h : WellFormed d) :
    WellFormed (l.foldl (fun d x => (receive x.1 x.2 d).1) d) := by
  induction l generalizing d with
  | nil => exact h
  | cons a l ih =>
    exact ih (fun x hx => hm x (List.mem_cons_of_mem _ hx)) _
      (receive_wellFormed a.1 a.2 (hm a List.mem_cons_self) d h)

end FiveGLean.TS38331.Reception
