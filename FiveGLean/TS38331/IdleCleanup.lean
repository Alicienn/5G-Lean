/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.ReestablishmentInvariants

/-!
# TS 38.331 clause 5.3.11: going to `RRC_IDLE`

What the actions upon going to `RRC_IDLE` leave of the dedicated configuration,
and what they tell lower and upper layers. The timers (T302 and the others) are
those of the UE machine (`UE.goIdle`); `Dedicated` runs both together.

The measurement variables keep the identities that are not conditional, and the
application layer measurement configurations with
`appLayerIdleInactiveConfig` survive.
-/

namespace FiveGLean.TS38331.IdleCleanup

open FiveGLean.Spec FiveGLean.TS38331.Reception

inductive Out where
  | resetMac
  | ceaseForwarding
  | stopT390
  | barringAlleviation
  | discardReselectionPriorities
  | stopT320
  | releaseSlIndirectIdentities
  | triggerPc5Release
  | considerN3cUnused
  | upperAppLayerReleased (id : Nat)
  | upperRanVisibleReleased (id : Nat)
  | discardRanVisibleReports (id : Nat)
  | startIdleAppLayer (id : Nat)
  | discardSegments
  | selectCell
  /-- Cell selection, relay selection, or both. -/
  | selectCellOrRelay
  deriving Repr, DecidableEq

structure Ctx where
  ncrMt : Bool := false
  t390Running : Bool := false
  leavingInactive : Bool := false
  /-- Going to `RRC_IDLE` was triggered by an `RRCRelease` message. -/
  byRelease : Bool := true
  remoteCapable : Bool := false
  /-- Triggered by inter-RAT cell reselection from inactive or idle, by selecting
  an inter-RAT cell while T311 ran, or an E-UTRA cell for EPS fallback. -/
  interRatSelected : Bool := false
  deriving Repr, DecidableEq

/-- The application layer measurement configurations that survive, and the
pending reports without those of the released ones. -/
def keptApp (s : ReconfigContent.AppState) : ReconfigContent.AppState :=
  let gone := (s.configs.filter fun c => !c.idleInactive).map (·.id)
  { configs := s.configs.filter (·.idleInactive),
    pending := s.pending.filter fun p => !gone.contains p.1,
    released := s.released ++ gone }

/-- The dedicated configuration after the actions. -/
def released (d : Config) : Config :=
  { rlfReport := d.rlfReport, meas := Reest.removeCondMeas d.meas,
    scgMeas := Reest.removeCondMeas d.scgMeas, app := keptApp d.app }

/-- What lower and upper layers are told. -/
def instructions (c : Ctx) (d : Config) : List Out :=
  [.resetMac] ++ (if c.ncrMt then [.ceaseForwarding] else [])
  ++ (if c.t390Running then [.stopT390, .barringAlleviation] else [])
  ++ (if c.leavingInactive && !c.byRelease then [.discardReselectionPriorities, .stopT320]
      else [])
  ++ (if d.indirectRelay.isSome then [.releaseSlIndirectIdentities, .triggerPc5Release] else [])
  ++ (if d.n3cIndirect.isSome || d.n3cRelayConfig then [.considerN3cUnused] else [])
  ++ (d.app.configs.filter fun x => !x.idleInactive).map (fun x => .upperAppLayerReleased x.id)
  ++ (d.app.configs.filter (·.idleInactive)).flatMap (fun x =>
      [.upperRanVisibleReleased x.id, .discardRanVisibleReports x.id, .startIdleAppLayer x.id])
  ++ [.discardSegments]
  ++ (if c.interRatSelected then []
      else if c.remoteCapable then [.selectCellOrRelay] else [.selectCell])

/-- The actions upon going to `RRC_IDLE` on the dedicated configuration. -/
def release (c : Ctx) (d : Config) : Config × List Out := (released d, instructions c d)

/-! ### The resulting configuration -/

/-- The radio configuration is that after power-on: MAC, RLC, BAP, PDCP and
SDAP, relay channels and SRAP. -/
@[req "REQ-38331-5.3.11-032" "REQ-38331-5.3.11-044"]
theorem radio_released (d : Config) :
    (released d).mcg = {} ∧ (released d).scg = { hasMac := false } ∧
      (released d).bearers = {} ∧ (released d).bap = {} ∧ (released d).srapRemote = false ∧
      (released d).csiLog = [] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

@[req "REQ-38331-5.3.11-018" "REQ-38331-5.3.11-019" "REQ-38331-5.3.11-020"
  "REQ-38331-5.3.11-021"]
theorem configured_items_released (d : Config) :
    (released d).aerial = none ∧ (released d).ltm = { configured := false } ∧
      (released d).cond = {} ∧ (released d).scgCond = {} ∧
      (released d).cond.servingSecurityCellSetId = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

@[req "REQ-38331-5.3.11-026" "REQ-38331-5.3.11-028" "REQ-38331-5.3.11-030"]
theorem indirect_paths_released (d : Config) :
    (released d).indirectRelay = none ∧ (released d).n3cIndirect = none ∧
      (released d).n3cRelayConfig = false :=
  ⟨rfl, rfl, rfl⟩

/-- No conditional measurement identity remains in the measurement variables. -/
@[req "REQ-38331-5.3.11-024"]
theorem cond_measIds_removed (d : Config) :
    (∀ m ∈ (released d).meas.measIds, Reest.isCondTrigger d.meas m = false) ∧
      ∀ m ∈ (released d).scgMeas.measIds, Reest.isCondTrigger d.scgMeas m = false :=
  ⟨Reest.cond_measIds_removed _, Reest.cond_measIds_removed _⟩

@[req "REQ-38331-5.3.11-022"]
theorem cond_reports_removed (d : Config) (m : MeasCfg.MeasId) (hm : m ∈ d.meas.measIds)
    (h : Reest.isCondTrigger d.meas m = true) :
    ∀ r ∈ (released d).meas.reports, r.id ≠ m.report :=
  Reest.cond_reports_removed _ m hm h

@[req "REQ-38331-5.3.11-023"]
theorem cond_only_objects_removed (d : Config) (o : MeasCfg.MeasObject)
    (ho : o ∈ d.meas.objects) :
    o ∈ (released d).meas.objects ↔
      (∀ m ∈ d.meas.measIds, m.obj = o.id → Reest.isCondTrigger d.meas m = false) ∨
        ∃ m ∈ (released d).meas.measIds, m.obj = o.id :=
  Reest.cond_only_objects_removed _ o ho

/-- Only the application layer measurement configurations kept for idle and
inactive remain. -/
@[req "REQ-38331-5.3.11-035" "REQ-38331-5.3.11-037"]
theorem app_configs_released (d : Config) :
    ∀ x ∈ (released d).app.configs, x.idleInactive = true := fun _ h =>
  (List.mem_filter.mp h).2

/-- The unsent reports of a released configuration are discarded. -/
@[req "REQ-38331-5.3.11-036"]
theorem app_reports_discarded (d : Config) (x : ReconfigContent.AppConfig)
    (hx : x ∈ d.app.configs) (h : x.idleInactive = false) :
    ∀ p ∈ (released d).app.pending, p.1 ≠ x.id := by
  intro p hp he
  have := (List.mem_filter.mp hp).2
  have mem : x.id ∈ (d.app.configs.filter fun c => !c.idleInactive).map (·.id) :=
    List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, by simp [h]⟩, rfl⟩
  rw [he] at this
  simp [mem] at this

/-! ### What is told -/

@[req "REQ-38331-5.3.11-002" "REQ-38331-5.3.11-003" "REQ-38331-5.3.11-041"]
theorem mac_and_segments (c : Ctx) (d : Config) :
    .resetMac ∈ instructions c d ∧ (c.ncrMt = true → .ceaseForwarding ∈ instructions c d) ∧
      .discardSegments ∈ instructions c d := by
  refine ⟨?_, fun h => ?_, ?_⟩ <;> simp [instructions, *]

@[req "REQ-38331-5.3.11-010" "REQ-38331-5.3.11-011" "REQ-38331-5.3.11-012"]
theorem barring_and_priorities (c : Ctx) (d : Config) :
    (c.t390Running = true →
      .stopT390 ∈ instructions c d ∧ .barringAlleviation ∈ instructions c d) ∧
    (c.leavingInactive = true → c.byRelease = false → .stopT320 ∈ instructions c d) := by
  refine ⟨fun h => ?_, fun h h' => ?_⟩ <;> simp [instructions, *]

@[req "REQ-38331-5.3.11-027" "REQ-38331-5.3.11-029" "REQ-38331-5.3.11-031"]
theorem indirect_paths_told (c : Ctx) (d : Config) :
    (d.indirectRelay.isSome = true → .triggerPc5Release ∈ instructions c d) ∧
    (d.n3cIndirect.isSome = true ∨ d.n3cRelayConfig = true →
      .considerN3cUnused ∈ instructions c d) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp [instructions, h]
  · rcases h with h | h <;> simp [instructions, h]

/-- Upper layers hear of each released application layer measurement
configuration; a configuration kept for idle and inactive only loses its RAN
visible part and starts procedure 5.5b.1.2. -/
@[req "REQ-38331-5.3.11-034" "REQ-38331-5.3.11-038" "REQ-38331-5.3.11-039"
  "REQ-38331-5.3.11-040"]
theorem app_layer_told (c : Ctx) (d : Config) (x : ReconfigContent.AppConfig)
    (hx : x ∈ d.app.configs) :
    (x.idleInactive = false → .upperAppLayerReleased x.id ∈ instructions c d) ∧
    (x.idleInactive = true → .upperRanVisibleReleased x.id ∈ instructions c d ∧
      .discardRanVisibleReports x.id ∈ instructions c d ∧
      .startIdleAppLayer x.id ∈ instructions c d) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have : (.upperAppLayerReleased x.id : Out) ∈
        (d.app.configs.filter fun x => !x.idleInactive).map (fun x => .upperAppLayerReleased x.id) :=
      List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, by simp [h]⟩, rfl⟩
    simp only [instructions, List.mem_append, this, true_or, or_true]
  · have : ∀ o ∈ [Out.upperRanVisibleReleased x.id, .discardRanVisibleReports x.id,
        .startIdleAppLayer x.id], o ∈ (d.app.configs.filter (·.idleInactive)).flatMap (fun x =>
          [.upperRanVisibleReleased x.id, .discardRanVisibleReports x.id,
            .startIdleAppLayer x.id]) := fun o ho =>
      List.mem_flatMap.mpr ⟨x, List.mem_filter.mpr ⟨hx, h⟩, ho⟩
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [instructions, List.mem_append] <;>
      exact Or.inl (Or.inl (Or.inr (this _ (by simp))))

/-- Cell selection, or relay selection too for a UE that can be a remote UE,
unless an inter-RAT cell was what brought the UE to idle. -/
@[req "REQ-38331-5.3.11-042" "REQ-38331-5.3.11-043"]
theorem selection (c : Ctx) (d : Config) (h : c.interRatSelected = false) :
    (if c.remoteCapable then .selectCellOrRelay else .selectCell) ∈ instructions c d := by
  cases hr : c.remoteCapable <;> simp [instructions, h, hr]

/-! ### Properties -/

theorem keptApp_idem (s : ReconfigContent.AppState) : keptApp (keptApp s) = keptApp s := by
  have h : ((s.configs.filter (·.idleInactive)).filter fun c => !c.idleInactive) = [] := by
    simp [List.filter_filter]
  have k : (s.configs.filter (·.idleInactive)).filter (·.idleInactive)
      = s.configs.filter (·.idleInactive) := by
    simp [List.filter_filter]
  simp [keptApp, h, k]

/-- Going to idle again changes nothing. -/
theorem released_idem (d : Config) : released (released d) = released d := by
  simp [released, Reest.removeCondMeas_idem, keptApp_idem]

theorem released_wellFormed (d : Config) (h : WellFormed d) : WellFormed (released d) :=
  { wellFormed_default with
    meas := Reest.removeCondMeas_wf _ h.meas
    scgMeas := Reest.removeCondMeas_wf _ h.scgMeas }

/-! ## Examples -/

#guard (release {} { app := { configs := [⟨1, false, []⟩, ⟨2, true, []⟩] } }).1.app.configs.map
  (·.id) = [2]
#guard (release { remoteCapable := true } {}).2 = [.resetMac, .discardSegments, .selectCellOrRelay]

end FiveGLean.TS38331.IdleCleanup
