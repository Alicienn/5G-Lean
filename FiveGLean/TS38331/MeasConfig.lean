/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.MeasLogging

/-!
# TS 38.331 clause 5.5.2: measurement configuration

`VarMeasConfig` with its measurement objects, reporting configurations and
measurement identities, the order in which a received `measConfig` is applied,
the timers T321 and T322, and the measurement gaps and SSB timing windows.

The invariant `VarMeas.Wf` says that every measurement identity refers to a
configured object and reporting configuration, and that no report entry or
timer outlives its identity. Every configuration step preserves it.
-/

namespace FiveGLean.TS38331.MeasCfg

open FiveGLean.Spec

/-! ## Variables -/

/-- The radio technology of a measurement object. -/
inductive ObjRat where
  | nr (fr2 : Bool)
  | eutra
  | utraFdd
  | relayUe
  deriving Repr, DecidableEq

/-- A measurement object: the cell lists are pairs of an index (a PCI or a
`pci-RangeIndex`) and its value. -/
structure MeasObject where
  id : Nat
  rat : ObjRat
  cells : List (Nat × Nat) := []
  excluded : List (Nat × Nat) := []
  allowed : List (Nat × Nat) := []
  txPoolMeas : List (Nat × Nat) := []
  ssbPositionQclCells : List (Nat × Nat) := []
  ccaCells : List (Nat × Nat) := []
  /-- The other fields, as one value. -/
  other : Nat := 0
  deriving Repr, DecidableEq

/-- The `reportType` of a reporting configuration. -/
inductive ReportType where
  | periodical
  | eventTriggered
  | reportCgi (autonomousGaps : Bool)
  | reportSftd (drxNeighMeas : Bool)
  | onScellActivation
  | condTrigger
  deriving Repr, DecidableEq

structure ReportConfig where
  id : Nat
  type : ReportType
  /-- `ul-DelayValueConfig` or `ul-ExcessDelayConfig` is configured. -/
  delayConfig : Bool := false
  deriving Repr, DecidableEq

structure MeasId where
  id : Nat
  obj : Nat
  report : Nat
  deriving Repr, DecidableEq

/-- A timer attached to a measurement identity, with its value in
milliseconds. -/
inductive MeasTimer where
  | periodical
  | t321 (ms : Nat)
  | t322 (ms : Nat)
  deriving Repr, DecidableEq

/-- The `quantityConfig` parameters, one set per radio technology. -/
structure QuantityParams where
  nr : Option Nat := none
  eutra : Option Nat := none
  utraFdd : Option Nat := none
  deriving Repr, DecidableEq

/-- `VarMeasConfig` and `VarMeasReportList`. -/
structure VarMeas where
  objects : List MeasObject := []
  reports : List ReportConfig := []
  measIds : List MeasId := []
  /-- The `measId`s that have a measurement reporting entry. -/
  reportList : List Nat := []
  timers : List (Nat × MeasTimer) := []
  /-- The `measId`s for which a `timeToTrigger` is running. -/
  timeToTrigger : List Nat := []
  quantityConfig : QuantityParams := {}
  deriving Repr

/-- Every identity refers to configured entries, and nothing is kept for an
identity that is gone. -/
structure VarMeas.Wf (s : VarMeas) : Prop where
  obj : ∀ m ∈ s.measIds, ∃ o ∈ s.objects, o.id = m.obj
  report : ∀ m ∈ s.measIds, ∃ r ∈ s.reports, r.id = m.report
  entry : ∀ i ∈ s.reportList, ∃ m ∈ s.measIds, m.id = i
  timer : ∀ t ∈ s.timers, ∃ m ∈ s.measIds, m.id = t.1

theorem wf_empty : ({} : VarMeas).Wf := ⟨by simp, by simp, by simp, by simp⟩

/-- An entering or leaving condition of `measId` starts to hold: its
`timeToTrigger` runs. -/
def VarMeas.startTimeToTrigger (s : VarMeas) (measId : Nat) : VarMeas :=
  { s with timeToTrigger := measId :: s.timeToTrigger }

/-- Remove the report entry, stop the timers and reset the `timeToTrigger` of
the given identities. -/
def VarMeas.forget (s : VarMeas) (ids : List Nat) : VarMeas :=
  { s with
    reportList := s.reportList.filter fun i => !ids.contains i
    timers := s.timers.filter fun t => !ids.contains t.1
    timeToTrigger := s.timeToTrigger.filter fun i => !ids.contains i }

/-- Nothing is left running or reported for the forgotten identities. -/
theorem forgotten_leave_nothing (s : VarMeas) (ids : List Nat) :
    (∀ t ∈ (s.forget ids).timers, t.1 ∉ ids) ∧ ∀ i ∈ (s.forget ids).reportList, i ∉ ids := by
  refine ⟨fun t h => ?_, fun i h => ?_⟩
  · simpa [VarMeas.forget] using (List.mem_filter.mp h).2
  · simpa using (List.mem_filter.mp h).2

/-- Replace the entry with the same key, or add it. -/
def upsert {α : Type} (key : α → Nat) (x : α) (l : List α) : List α :=
  x :: l.filter fun y => key y != key x

theorem mem_upsert_self {α : Type} (key : α → Nat) (x : α) (l : List α) : x ∈ upsert key x l := by
  simp [upsert]

/-- An upsert keeps an entry with every key that was there. -/
theorem exists_key_upsert {α : Type} (key : α → Nat) (x : α) (l : List α) (k : Nat)
    (h : ∃ y ∈ l, key y = k) : ∃ y ∈ upsert key x l, key y = k := by
  obtain ⟨y, hy, rfl⟩ := h
  by_cases hk : key y = key x
  · exact ⟨x, mem_upsert_self key x l, hk.symm⟩
  · exact ⟨y, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hy, by simpa using hk⟩), rfl⟩

/-! ## Removal (5.5.2.2, 5.5.2.4, 5.5.2.6) -/

/-- The identities that satisfy `p`. -/
def VarMeas.idsWhere (s : VarMeas) (p : MeasId → Bool) : List Nat :=
  (s.measIds.filter p).map (·.id)

/-- Drop the identities that satisfy `p`, with their entries and timers. -/
def VarMeas.dropWhere (s : VarMeas) (p : MeasId → Bool) : VarMeas :=
  { s.forget (s.idsWhere p) with
    measIds := s.measIds.filter fun m => !(s.idsWhere p).contains m.id }

theorem mem_dropWhere (s : VarMeas) (p : MeasId → Bool) (m : MeasId)
    (h : m ∈ (s.dropWhere p).measIds) : m ∈ s.measIds ∧ p m = false := by
  simp only [VarMeas.dropWhere, List.mem_filter] at h
  refine ⟨h.1, ?_⟩
  cases hp : p m
  · rfl
  · have : m.id ∈ s.idsWhere p := List.mem_map_of_mem (List.mem_filter.mpr ⟨h.1, hp⟩)
    simp [this] at h

private theorem kept_identity (s : VarMeas) (p : MeasId → Bool) (i : Nat)
    (hi : (!(s.idsWhere p).contains i) = true) (h : ∃ m ∈ s.measIds, m.id = i) :
    ∃ m ∈ (s.dropWhere p).measIds, m.id = i := by
  obtain ⟨m, hm, rfl⟩ := h
  exact ⟨m, List.mem_filter.mpr ⟨hm, hi⟩, rfl⟩

theorem wf_dropWhere (s : VarMeas) (p : MeasId → Bool) (h : s.Wf) : (s.dropWhere p).Wf := by
  refine ⟨fun m hm => ?_, fun m hm => ?_, fun i hi => ?_, fun t ht => ?_⟩
  · exact h.obj m (mem_dropWhere s p m hm).1
  · exact h.report m (mem_dropWhere s p m hm).1
  · obtain ⟨hi, hk⟩ := List.mem_filter.mp hi
    exact kept_identity s p i hk (h.entry i hi)
  · obtain ⟨ht, hk⟩ := List.mem_filter.mp ht
    exact kept_identity s p t.1 hk (h.timer t ht)

/-- `measIdToRemoveList`. -/
@[req "REQ-38331-5.5.2.2-002" "REQ-38331-5.5.2.2-003" "REQ-38331-5.5.2.2-004"]
def removeMeasIds (s : VarMeas) (ids : List Nat) : VarMeas :=
  s.dropWhere fun m => ids.contains m.id

/-- The identities whose fast unknown SCell activation reporting has to be
disabled. -/
@[req "REQ-38331-5.5.2.2-005"]
def scellReportingToDisable (s : VarMeas) (ids : List Nat) : List Nat :=
  s.idsWhere fun m => ids.contains m.id &&
    s.reports.any fun r => r.id == m.report && r.type == .onScellActivation

/-- `measObjectToRemoveList`: the object, then every identity that used it. -/
@[req "REQ-38331-5.5.2.4-002" "REQ-38331-5.5.2.4-003"
  "REQ-38331-5.5.2.4-004" "REQ-38331-5.5.2.4-005"]
def removeObjects (s : VarMeas) (ids : List Nat) : VarMeas :=
  { s.dropWhere (fun m => ids.contains m.obj) with
    objects := s.objects.filter fun o => !ids.contains o.id }

/-- `reportConfigToRemoveList`. -/
@[req "REQ-38331-5.5.2.6-002" "REQ-38331-5.5.2.6-003"
  "REQ-38331-5.5.2.6-004" "REQ-38331-5.5.2.6-005"]
def removeReports (s : VarMeas) (ids : List Nat) : VarMeas :=
  { s.dropWhere (fun m => ids.contains m.report) with
    reports := s.reports.filter fun r => !ids.contains r.id }

/-- A removed object takes its identities' entries and timers with it. -/
theorem wf_removeObjects (s : VarMeas) (ids : List Nat) (h : s.Wf) : (removeObjects s ids).Wf := by
  have hd := wf_dropWhere s (fun m => ids.contains m.obj) h
  refine ⟨fun m hm => ?_, hd.report, hd.entry, hd.timer⟩
  have hm' := mem_dropWhere s (fun m => ids.contains m.obj) m hm
  obtain ⟨o, ho, hoe⟩ := h.obj m hm'.1
  refine ⟨o, List.mem_filter.mpr ⟨ho, ?_⟩, hoe⟩
  rw [hoe]
  simp only [hm'.2, Bool.not_false]

theorem wf_removeReports (s : VarMeas) (ids : List Nat) (h : s.Wf) : (removeReports s ids).Wf := by
  have hd := wf_dropWhere s (fun m => ids.contains m.report) h
  refine ⟨hd.obj, fun m hm => ?_, hd.entry, hd.timer⟩
  have hm' := mem_dropWhere s (fun m => ids.contains m.report) m hm
  obtain ⟨r, hr, hre⟩ := h.report m hm'.1
  refine ⟨r, List.mem_filter.mpr ⟨hr, ?_⟩, hre⟩
  rw [hre]
  simp only [hm'.2, Bool.not_false]

theorem wf_removeMeasIds (s : VarMeas) (ids : List Nat) (h : s.Wf) : (removeMeasIds s ids).Wf :=
  wf_dropWhere s _ h

/-! ## Measurement identity addition and modification (5.5.2.3) -/

/-- The UE facts that set the value of T321. -/
structure TimerUe where
  /-- A RedCap or eRedCap UE with one Rx branch. -/
  redcap1RxFr1 : Bool := false
  /-- A RedCap UE with one Rx branch. -/
  redcap1RxFr2 : Bool := false
  deriving Repr

/-- The value of T321 for a CGI report on an object, in milliseconds. -/
def t321Ms (u : TimerUe) (rat : ObjRat) (autonomousGaps : Bool) : Nat :=
  match rat with
  | .nr false => if autonomousGaps && u.redcap1RxFr1 then 3000 else 2000
  | .nr true => if autonomousGaps then (if u.redcap1RxFr2 then 6000 else 5000) else 16000
  | _ => if autonomousGaps then 200 else 1000

/-- The timer that the addition of an identity starts. -/
def startTimer (u : TimerUe) (rat : ObjRat) : ReportType → Option MeasTimer
  | .reportCgi autonomous =>
    match rat with
    | .nr _ | .eutra => some (.t321 (t321Ms u rat autonomous))
    | _ => none
  | .reportSftd true =>
    match rat with
    | .nr false => some (.t322 3000)
    | .nr true => some (.t322 24000)
    | _ => none
  | _ => none

/-- One entry of `measIdToAddModList`: replace or add it, forget its report
entry and timers, and start T321 or T322 when the report type asks for it. -/
@[req "REQ-38331-5.5.2.3-002" "REQ-38331-5.5.2.3-003"
  "REQ-38331-5.5.2.3-004" "REQ-38331-5.5.2.3-005"]
def addModMeasId (u : TimerUe) (s : VarMeas) (m : MeasId) : VarMeas :=
  let s' := { s.forget [m.id] with measIds := upsert (·.id) m s.measIds }
  match s.objects.find? (·.id == m.obj), s.reports.find? (·.id == m.report) with
  | some o, some r =>
    match startTimer u o.rat r.type with
    | some t => { s' with timers := (m.id, t) :: s'.timers }
    | none => s'
  | _, _ => s'

/-- Fast unknown SCell activation reporting is enabled for such identities. -/
def enablesScellReporting (s : VarMeas) (m : MeasId) : Bool :=
  s.reports.any fun r => r.id == m.report && r.type == .onScellActivation

/-- What the measurement procedures tell lower layers. -/
inductive Indication where
  /-- Enable or disable the measurement reporting for fast unknown SCell
  activation of a `measId`. -/
  | scellReporting (measId : Nat) (enable : Bool)
  deriving Repr, DecidableEq

/-- What lower layers are told when a `measId` is added. -/
@[req "REQ-38331-5.5.2.3-016"]
def addedIndications (s : VarMeas) (m : MeasId) : List Indication :=
  if enablesScellReporting s m then [.scellReporting m.id true] else []

/-- The timer an addition starts is running afterwards. -/
private theorem started (u : TimerUe) (s : VarMeas) (m : MeasId) (o : MeasObject)
    (r : ReportConfig) (t : MeasTimer)
    (ho : s.objects.find? (·.id == m.obj) = some o)
    (hr : s.reports.find? (·.id == m.report) = some r)
    (ht : startTimer u o.rat r.type = some t) : (m.id, t) ∈ (addModMeasId u s m).timers := by
  simp [addModMeasId, ho, hr, ht]

/-- CGI reporting of an E-UTRA object starts T321 with 200 ms when
`useAutonomousGaps` is included and 1 s otherwise. -/
@[req "REQ-38331-5.5.2.3-006" "REQ-38331-5.5.2.3-007"]
theorem starts_t321_eutra (u : TimerUe) (s : VarMeas) (m : MeasId) (o : MeasObject)
    (r : ReportConfig) (autonomousGaps : Bool)
    (ho : s.objects.find? (·.id == m.obj) = some o)
    (hr : s.reports.find? (·.id == m.report) = some r) (hrat : o.rat = .eutra)
    (hcgi : r.type = .reportCgi autonomousGaps) :
    (m.id, .t321 (if autonomousGaps then 200 else 1000)) ∈ (addModMeasId u s m).timers :=
  started u s m o r _ ho hr (by simp [startTimer, t321Ms, hrat, hcgi])

/-- CGI reporting of an FR1 object: 3 s with autonomous gaps for an (e)RedCap UE
with one Rx branch, otherwise 2 s. -/
@[req "REQ-38331-5.5.2.3-008" "REQ-38331-5.5.2.3-009" "REQ-38331-5.5.2.3-010"]
theorem starts_t321_fr1 (u : TimerUe) (s : VarMeas) (m : MeasId) (o : MeasObject)
    (r : ReportConfig) (autonomousGaps : Bool)
    (ho : s.objects.find? (·.id == m.obj) = some o)
    (hr : s.reports.find? (·.id == m.report) = some r) (hrat : o.rat = .nr false)
    (hcgi : r.type = .reportCgi autonomousGaps) :
    (m.id, .t321 (if autonomousGaps && u.redcap1RxFr1 then 3000 else 2000))
      ∈ (addModMeasId u s m).timers :=
  started u s m o r _ ho hr (by simp [startTimer, t321Ms, hrat, hcgi])

/-- CGI reporting of an FR2 object: with autonomous gaps 6 s for a RedCap UE
with one Rx branch and 5 s otherwise; 16 s without them. -/
@[req "REQ-38331-5.5.2.3-011" "REQ-38331-5.5.2.3-012" "REQ-38331-5.5.2.3-013"]
theorem starts_t321_fr2 (u : TimerUe) (s : VarMeas) (m : MeasId) (o : MeasObject)
    (r : ReportConfig) (autonomousGaps : Bool)
    (ho : s.objects.find? (·.id == m.obj) = some o)
    (hr : s.reports.find? (·.id == m.report) = some r) (hrat : o.rat = .nr true)
    (hcgi : r.type = .reportCgi autonomousGaps) :
    (m.id, .t321 (if autonomousGaps then (if u.redcap1RxFr2 then 6000 else 5000) else 16000))
      ∈ (addModMeasId u s m).timers :=
  started u s m o r _ ho hr (by simp [startTimer, t321Ms, hrat, hcgi])

/-- SFTD reporting with `drx-SFTD-NeighMeas` starts T322: 3 s on FR1 and 24 s on
FR2. -/
@[req "REQ-38331-5.5.2.3-014" "REQ-38331-5.5.2.3-015"]
theorem starts_t322 (u : TimerUe) (s : VarMeas) (m : MeasId) (o : MeasObject)
    (r : ReportConfig) (fr2 : Bool)
    (ho : s.objects.find? (·.id == m.obj) = some o)
    (hr : s.reports.find? (·.id == m.report) = some r) (hrat : o.rat = .nr fr2)
    (hsftd : r.type = .reportSftd true) :
    (m.id, .t322 (if fr2 then 24000 else 3000)) ∈ (addModMeasId u s m).timers :=
  started u s m o r _ ho hr (by cases fr2 <;> simp [startTimer, hrat, hsftd])

private theorem wf_addModBase (s : VarMeas) (m : MeasId) (h : s.Wf)
    (ho : ∃ o ∈ s.objects, o.id = m.obj) (hr : ∃ r ∈ s.reports, r.id = m.report) :
    ({ s.forget [m.id] with measIds := upsert (·.id) m s.measIds }).Wf := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun i hi => ?_, fun t ht => ?_⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact ho
    · exact h.obj x (List.mem_filter.mp hx).1
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact hr
    · exact h.report x (List.mem_filter.mp hx).1
  · exact exists_key_upsert _ m _ _ (h.entry i (List.mem_filter.mp hi).1)
  · exact exists_key_upsert _ m _ _ (h.timer t (List.mem_filter.mp ht).1)

/-- An identity whose object and reporting configuration are configured, as
5.5.2.3 requires of the network, keeps the variable well formed. -/
theorem wf_addModMeasId (u : TimerUe) (s : VarMeas) (m : MeasId) (h : s.Wf)
    (ho : ∃ o ∈ s.objects, o.id = m.obj) (hr : ∃ r ∈ s.reports, r.id = m.report) :
    (addModMeasId u s m).Wf := by
  have base := wf_addModBase s m h ho hr
  unfold addModMeasId
  dsimp only
  split
  · split
    · refine ⟨base.obj, base.report, base.entry, fun t ht => ?_⟩
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨m, mem_upsert_self _ m _, rfl⟩
      · exact base.timer t ht
    · exact base
  · exact base

/-! ## Object and reporting configuration addition (5.5.2.5, 5.5.2.7) -/

/-- The remove and add/modify lists of a received measurement object. -/
structure ListUpdate where
  remove : List Nat := []
  addMod : List (Nat × Nat) := []
  deriving Repr

/-- Apply the removal list, then each add or modify entry. -/
@[req "REQ-38331-5.5.2.5-003" "REQ-38331-5.5.2.5-004" "REQ-38331-5.5.2.5-005"]
def applyList (l : List (Nat × Nat)) (u : ListUpdate) : List (Nat × Nat) :=
  u.addMod.foldl (fun acc e => upsert (·.1) e acc) (l.filter fun e => !u.remove.contains e.1)

/-- A received `measObject`. -/
structure ObjectUpdate where
  id : Nat
  rat : ObjRat
  other : Nat := 0
  cells : ListUpdate := {}
  excluded : ListUpdate := {}
  allowed : ListUpdate := {}
  txPoolMeas : ListUpdate := {}
  ssbPositionQclCells : ListUpdate := {}
  ccaCells : ListUpdate := {}
  deriving Repr

/-- The entry after a received update: fields replaced, lists updated. -/
@[req "REQ-38331-5.5.2.5-002"]
def mergeObject (old : Option MeasObject) (u : ObjectUpdate) : MeasObject :=
  let o := old.getD { id := u.id, rat := u.rat }
  { id := u.id, rat := u.rat, other := u.other,
    cells := applyList o.cells u.cells,
    excluded := applyList o.excluded u.excluded,
    allowed := applyList o.allowed u.allowed,
    txPoolMeas := applyList o.txPoolMeas u.txPoolMeas,
    ssbPositionQclCells := applyList o.ssbPositionQclCells u.ssbPositionQclCells,
    ccaCells := applyList o.ccaCells u.ccaCells }

private theorem mem_applyList_removed (l : List (Nat × Nat)) (u : ListUpdate) (i : Nat)
    (hr : i ∈ u.remove) (ha : ∀ a ∈ u.addMod, a.1 ≠ i) : ∀ e ∈ applyList l u, e.1 ≠ i := by
  unfold applyList
  have key : ∀ (adds : List (Nat × Nat)) (acc : List (Nat × Nat)), (∀ a ∈ adds, a.1 ≠ i) →
      (∀ e ∈ acc, e.1 ≠ i) →
      ∀ e ∈ adds.foldl (fun acc e => upsert (·.1) e acc) acc, e.1 ≠ i := by
    intro adds
    induction adds with
    | nil => exact fun acc _ h => h
    | cons a as ih =>
      intro acc had hacc
      refine ih _ (fun x hx => had x (List.mem_cons_of_mem _ hx)) fun e he => ?_
      rcases List.mem_cons.mp he with rfl | he
      · exact had _ List.mem_cons_self
      · exact hacc e (List.mem_filter.mp he).1
  refine key _ _ ha fun e he h => ?_
  have := (List.mem_filter.mp he).2
  simp [h, hr] at this

private theorem mem_applyList_added (l : List (Nat × Nat)) (u : ListUpdate) (x : Nat × Nat)
    (hu : (u.addMod.map (·.1)).Nodup) (hx : x ∈ u.addMod) :
    x ∈ applyList l u ∧ ∀ e ∈ applyList l u, e.1 = x.1 → e = x := by
  unfold applyList
  have keep : ∀ (adds : List (Nat × Nat)) (acc : List (Nat × Nat)) (y : Nat × Nat),
      (∀ a ∈ adds, a.1 ≠ y.1) → y ∈ acc → (∀ e ∈ acc, e.1 = y.1 → e = y) →
      y ∈ adds.foldl (fun acc e => upsert (·.1) e acc) acc ∧
        ∀ e ∈ adds.foldl (fun acc e => upsert (·.1) e acc) acc, e.1 = y.1 → e = y := by
    intro adds
    induction adds with
    | nil => exact fun acc y _ h1 h2 => ⟨h1, h2⟩
    | cons a as ih =>
      intro acc y had h1 h2
      have ha : a.1 ≠ y.1 := had a List.mem_cons_self
      refine ih _ y (fun z hz => had z (List.mem_cons_of_mem _ hz)) ?_ fun e he hk => ?_
      · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨h1, by simpa using fun h => ha h.symm⟩)
      · rcases List.mem_cons.mp he with rfl | he
        · exact absurd hk ha
        · exact h2 e (List.mem_filter.mp he).1 hk
  generalize (l.filter fun e => !u.remove.contains e.1) = acc
  induction hadd : u.addMod generalizing acc with
  | nil => rw [hadd] at hx; simp at hx
  | cons a as ih =>
    have step : ∀ (adds : List (Nat × Nat)) (acc : List (Nat × Nat)), x ∈ adds →
        (adds.map (·.1)).Nodup →
        x ∈ adds.foldl (fun acc e => upsert (·.1) e acc) acc ∧
          ∀ e ∈ adds.foldl (fun acc e => upsert (·.1) e acc) acc, e.1 = x.1 → e = x := by
      intro adds
      induction adds with
      | nil => intro _ h; simp at h
      | cons b bs ih2 =>
        intro acc h hn
        simp only [List.map_cons, List.nodup_cons] at hn
        rcases List.mem_cons.mp h with rfl | h
        · refine keep bs _ x (fun z hz e => hn.1 (List.mem_map.mpr ⟨z, hz, e⟩))
            (mem_upsert_self _ _ _) fun e he hk => ?_
          rcases List.mem_cons.mp he with rfl | he
          · rfl
          · have := (List.mem_filter.mp he).2
            simp [hk] at this
        · exact ih2 _ h hn.2
    rw [← hadd]
    exact step _ _ hx hu

/-- An index of `excludedCellsToRemoveList` or `allowedCellsToRemoveList` that
is not added again is gone from the list. -/
@[req "REQ-38331-5.5.2.5-006" "REQ-38331-5.5.2.5-009"]
theorem mergeObject_removes_ranges (old : Option MeasObject) (u : ObjectUpdate) (i : Nat) :
    (i ∈ u.excluded.remove → (∀ a ∈ u.excluded.addMod, a.1 ≠ i) →
      ∀ e ∈ (mergeObject old u).excluded, e.1 ≠ i) ∧
    (i ∈ u.allowed.remove → (∀ a ∈ u.allowed.addMod, a.1 ≠ i) →
      ∀ e ∈ (mergeObject old u).allowed, e.1 ≠ i) :=
  ⟨fun h ha => mem_applyList_removed _ _ _ h ha, fun h ha => mem_applyList_removed _ _ _ h ha⟩

/-- An entry of `excludedCellsToAddModList` replaces the one with its index or
is added: afterwards it is the only entry with that index. -/
@[req "REQ-38331-5.5.2.5-007" "REQ-38331-5.5.2.5-008"]
theorem mergeObject_addMod_excluded (old : Option MeasObject) (u : ObjectUpdate) (x : Nat × Nat)
    (hu : (u.excluded.addMod.map (·.1)).Nodup) (hx : x ∈ u.excluded.addMod) :
    x ∈ (mergeObject old u).excluded ∧ ∀ e ∈ (mergeObject old u).excluded, e.1 = x.1 → e = x :=
  mem_applyList_added _ _ _ hu hx

/-- The identities of the object whose report entries are discarded on its
update: all, except delay measurements that survive it. -/
def VarMeas.staleOnObjectUpdate (s : VarMeas) (delayKept : Bool) (obj : Nat) : List Nat :=
  s.idsWhere fun m => m.obj == obj &&
    !(delayKept && s.reports.any fun r => r.id == m.report && r.delayConfig)

/-- One entry of `measObjectToAddModList`. `delayKept` says whether the UE
supports uplink PDCP delay measurements across an object update. -/
def addModObject (delayKept : Bool) (s : VarMeas) (u : ObjectUpdate) : VarMeas :=
  let old := s.objects.find? (·.id == u.id)
  let s' := if old.isSome then s.forget (s.staleOnObjectUpdate delayKept u.id) else s
  { s' with objects := upsert (·.id) (mergeObject old u) s.objects }

/-- One entry of `reportConfigToAddModList`: replace or add it, and forget the
entries and timers of the identities that use it. -/
@[req "REQ-38331-5.5.2.7-002" "REQ-38331-5.5.2.7-003"
  "REQ-38331-5.5.2.7-004" "REQ-38331-5.5.2.7-005"]
def addModReport (s : VarMeas) (r : ReportConfig) : VarMeas :=
  let s' := s.forget (s.idsWhere fun m => m.report == r.id)
  { s' with reports := upsert (·.id) r s.reports }

private theorem wf_forget (s : VarMeas) (ids : List Nat) (h : s.Wf) : (s.forget ids).Wf :=
  ⟨h.obj, h.report, fun i hi => h.entry i (List.mem_filter.mp hi).1,
    fun t ht => h.timer t (List.mem_filter.mp ht).1⟩

theorem wf_addModObject (delayKept : Bool) (s : VarMeas) (u : ObjectUpdate) (h : s.Wf) :
    (addModObject delayKept s u).Wf := by
  have h' : (if (s.objects.find? (·.id == u.id)).isSome then
      s.forget (s.staleOnObjectUpdate delayKept u.id) else s).Wf := by
    split
    · exact wf_forget _ _ h
    · exact h
  refine ⟨fun m hm => ?_, h'.report, h'.entry, h'.timer⟩
  have hm' : m ∈ s.measIds := by
    simp only [addModObject] at hm
    split at hm <;> exact hm
  exact exists_key_upsert _ (mergeObject _ u) _ _ (h.obj m hm')

theorem wf_addModReport (s : VarMeas) (r : ReportConfig) (h : s.Wf) : (addModReport s r).Wf := by
  have h' := wf_forget s (s.idsWhere fun m => m.report == r.id) h
  exact ⟨h'.obj, fun m hm => exists_key_upsert _ r _ _ (h.report m hm), h'.entry, h'.timer⟩

/-! ## Quantity configuration (5.5.2.8) -/

/-- A new `quantityConfig` invalidates every report entry and timer. -/
@[req "REQ-38331-5.5.2.8-002" "REQ-38331-5.5.2.8-003" "REQ-38331-5.5.2.8-004"]
def applyQuantityConfig (s : VarMeas) (q : QuantityParams) : VarMeas :=
  { s.forget (s.measIds.map (·.id)) with
    quantityConfig :=
      { nr := q.nr <|> s.quantityConfig.nr, eutra := q.eutra <|> s.quantityConfig.eutra,
        utraFdd := q.utraFdd <|> s.quantityConfig.utraFdd } }


/-- The event triggered CSI logged measurement configurations of serving cells
whose `servingCellMO` uses the received `quantityConfig` start their
`timeToTrigger` again. -/
@[req "REQ-38331-5.5.2.8-005"]
def resetLoggedTimeToTrigger (configs : MeasLog.CsiConfigs)
    (usesQuantityConfig : Nat → Bool) : MeasLog.CsiConfigs :=
  configs.map fun c =>
    if c.eventTriggered && usesQuantityConfig c.id then { c with timeToTrigger := 0 } else c

theorem quantity_config_clears (s : VarMeas) (q : QuantityParams) (h : s.Wf) :
    (applyQuantityConfig s q).reportList = [] ∧ (applyQuantityConfig s q).timers = [] := by
  constructor
  · simp only [applyQuantityConfig, VarMeas.forget, List.filter_eq_nil_iff]
    intro i hi
    obtain ⟨m, hm, rfl⟩ := h.entry i hi
    simp [show m.id ∈ s.measIds.map (·.id) from List.mem_map_of_mem hm]
  · simp only [applyQuantityConfig, VarMeas.forget, List.filter_eq_nil_iff]
    intro t ht
    obtain ⟨m, hm, e⟩ := h.timer t ht
    simp [show t.1 ∈ s.measIds.map (·.id) from e ▸ List.mem_map_of_mem hm]

/-- The `quantityConfig` of a `measConfig`: when it is included, the whole
procedure of clause 5.5.2.8 runs, on the variable and on the CSI logged
measurement configurations of the serving cells, which are NR cells. -/
@[req "REQ-38331-5.5.2.1-006"]
def quantityConfigProcedure (s : VarMeas) (logged : MeasLog.CsiConfigs) :
    Option QuantityParams → VarMeas × MeasLog.CsiConfigs
  | some q => (applyQuantityConfig s q, resetLoggedTimeToTrigger logged fun _ => q.nr.isSome)
  | none => (s, logged)

/-! ## Order of application (5.5.2.1) -/

/-- The parts of a received `measConfig`. -/
inductive Part where
  | objectRemove
  | objectAddMod
  | reportRemove
  | reportAddMod
  | quantity
  | measIdRemove
  | measIdAddMod
  | gaps
  | gapSharing
  | sMeasure
  | effectiveWindow
  | speedState
  deriving Repr, DecidableEq

/-- The order of the specification. -/
def order : List Part :=
  [.objectRemove, .objectAddMod, .reportRemove, .reportAddMod, .quantity, .measIdRemove,
    .measIdAddMod, .gaps, .gapSharing, .sMeasure, .effectiveWindow, .speedState]

/-- The procedures run for the parts that the message includes, in order. -/
def steps (included : Part → Bool) : List Part := order.filter included

/-- Removals come before additions, and identities are added after the objects
and reporting configurations they name. -/
theorem references_before_identities (included : Part → Bool)
    (ho : included .objectAddMod = true) (hr : included .reportAddMod = true)
    (hm : included .measIdAddMod = true) :
    [Part.objectAddMod, .reportAddMod, .measIdAddMod].Sublist (steps included) := by
  have h : [Part.objectAddMod, .reportAddMod, .measIdAddMod].Sublist order := by decide
  have := h.filter included
  simpa [steps, ho, hr, hm] using this

/-- Gaps, gap sharing, the effective window and the speed state parameters are
applied after the identities. -/
theorem gaps_after_identities :
    order.idxOf .measIdAddMod < order.idxOf .gaps ∧
      order.idxOf .gaps < order.idxOf .gapSharing ∧
      order.idxOf .gapSharing < order.idxOf .effectiveWindow ∧
      order.idxOf .effectiveWindow < order.idxOf .speedState := by
  decide

/-! ## Gaps (5.5.2.9, 5.5.2.11, 5.5.2.12) -/

/-- The first subframe of a gap of repetition period `mgrp` (in ms) and offset
`offset`: `SFN mod T = offset / 10` and `subframe = offset mod 10` with
`T = mgrp / 10`. -/
def gapStart (mgrp offset sfn subframe : Nat) : Bool :=
  sfn % (mgrp / 10) == offset / 10 && subframe == offset % 10

/-- A gap starts exactly every `mgrp` milliseconds. -/
theorem gapStart_iff_periodic (t offset sfn subframe : Nat) (hs : subframe < 10)
    (ho : offset < 10 * t) :
    gapStart (10 * t) offset sfn subframe = true ↔ (10 * sfn + subframe) % (10 * t) = offset := by
  have hq : (10 * sfn + subframe) % (10 * t) = subframe + 10 * (sfn % t) := by
    rw [Nat.mod_mul]
    have h1 : (10 * sfn + subframe) % 10 = subframe := by omega
    have h2 : (10 * sfn + subframe) / 10 = sfn := by omega
    rw [h1, h2]
  have ht : 0 < t := by omega
  have hm := Nat.mod_lt sfn ht
  simp only [gapStart, Nat.mul_div_cancel_left t (by decide : 0 < 10), Bool.and_eq_true,
    beq_iff_eq, hq]
  omega

/-- How a gap was configured. -/
inductive GapSource where
  | legacy
  | gapConfig (preConfigured : Bool)
  | posGapConfig
  deriving Repr, DecidableEq

/-- Whether a configured gap is active; `none` leaves it to TS 38.133. -/
def gapActive : GapSource → Option Bool
  | .legacy => some true
  | .gapConfig true => none
  | .gapConfig false => some true
  | .posGapConfig => some false

/-- A `setup` or `release` of an optional configuration. -/
inductive SetupRelease where
  | setup (value : Nat)
  | release
  deriving Repr, DecidableEq

/-- A `setup` releases what was there before setting up the new value; an
absent field leaves the configuration. -/
def applySetup (current : Option Nat) : Option SetupRelease → Option Nat
  | some (.setup v) => some v
  | some .release => none
  | none => current

/-- The gap sharing configurations of FR1, of FR2 and per UE. -/
structure GapSharing where
  fr1 : Option Nat := none
  fr2 : Option Nat := none
  ue : Option Nat := none
  deriving Repr, DecidableEq

structure GapSharingUpdate where
  fr1 : Option SetupRelease := none
  fr2 : Option SetupRelease := none
  ue : Option SetupRelease := none
  deriving Repr, DecidableEq

@[req "REQ-38331-5.5.2.11-002" "REQ-38331-5.5.2.11-003" "REQ-38331-5.5.2.11-004"]
def gapSharingFr1 (g : GapSharing) (x : Option SetupRelease) : GapSharing :=
  { g with fr1 := applySetup g.fr1 x }

@[req "REQ-38331-5.5.2.11-005" "REQ-38331-5.5.2.11-006" "REQ-38331-5.5.2.11-007"]
def gapSharingFr2 (g : GapSharing) (x : Option SetupRelease) : GapSharing :=
  { g with fr2 := applySetup g.fr2 x }

@[req "REQ-38331-5.5.2.11-008" "REQ-38331-5.5.2.11-009" "REQ-38331-5.5.2.11-010"]
def gapSharingUe (g : GapSharing) (x : Option SetupRelease) : GapSharing :=
  { g with ue := applySetup g.ue x }

def applyGapSharing (g : GapSharing) (u : GapSharingUpdate) : GapSharing :=
  gapSharingUe (gapSharingFr2 (gapSharingFr1 g u.fr1) u.fr2) u.ue

/-- Applying the same command twice changes nothing more. -/
theorem applySetup_idempotent (c : Option Nat) (x : Option SetupRelease) :
    applySetup (applySetup c x) x = applySetup c x := by
  cases x with
  | none => rfl
  | some v => cases v <;> rfl

/-! ## SSB and RSSI measurement timing (5.5.2.10) -/

/-- An SMTC occasion: `SFN mod T = offset / 10` with `T = ceil(periodicity / 10)`;
the subframe is `offset mod 10`, or `offset` or `offset + 5` for a period of
five subframes. -/
@[req "REQ-38331-5.5.2.10-001"]
def smtcStart (periodicity offset sfn subframe : Nat) : Bool :=
  sfn % ((periodicity + 9) / 10) == offset / 10 &&
    if periodicity > 5 then subframe == offset % 10
    else subframe == offset || subframe == offset + 5

/-- With a period of five subframes the window opens every 5 ms. -/
theorem smtc5_periodic (offset sfn subframe : Nat) (hs : subframe < 10) (ho : offset < 5) :
    smtcStart 5 offset sfn subframe = true ↔ (10 * sfn + subframe) % 5 = offset := by
  have h0 : offset / 10 = 0 := by omega
  have h1 : (10 * sfn + subframe) % 5 = subframe % 5 := by omega
  simp only [smtcStart, h0, h1, show (5 + 9) / 10 = 1 from rfl, Nat.mod_one,
    show ¬5 > 5 by decide, ite_false, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, true_and]
  omega

/-- A timing configuration: periodicity, offset, duration and `ssb-ToMeasure`. -/
structure Smtc where
  periodicity : Nat
  offset : Nat
  duration : Nat
  toMeasure : Nat := 0
  deriving Repr, DecidableEq

/-- The value given to a cell by the element of a list whose `pci-List`
contains it. -/
def additionalSmtc {α : Type} (elements : List (List Nat × α)) (pci : Nat) : Option α :=
  (elements.find? fun e => e.1.contains pci).map (·.2)

/-- `smtc2` and `smtc2-LP`: their own periodicity, with offset and duration of
the first configuration. -/
@[req "REQ-38331-5.5.2.10-002" "REQ-38331-5.5.2.10-003"]
def smtc2Setup (elements : List (List Nat × Nat)) (pci : Nat) (smtc1 : Smtc) : Option Smtc :=
  (additionalSmtc elements pci).map fun p => { smtc1 with periodicity := p }

/-- The values given to a cell by every element of a list whose `pci-List`
contains it, one per element. -/
def additionalSmtcs {α : Type} (elements : List (List Nat × α)) (pci : Nat) : List α :=
  (elements.filter fun e => e.1.contains pci).map (·.2)

/-- `smtc3list` of an IAB-MT: each element that lists the cell sets up its own
additional configuration, with the periodicity, offset, duration and
`ssb-ToMeasure` of that element. -/
@[req "REQ-38331-5.5.2.10-004"]
def smtc3Setup (elements : List (List Nat × Smtc)) (pci : Nat) : List Smtc :=
  additionalSmtcs elements pci

/-- `smtc4list`: each element that lists the cell sets up its own additional
configuration, with its offset and the periodicity and duration of `smtc1`. -/
@[req "REQ-38331-5.5.2.10-005"]
def smtc4Setup (elements : List (List Nat × Nat)) (pci : Nat) (smtc1 : Smtc) : List Smtc :=
  (additionalSmtcs elements pci).map fun o => { smtc1 with offset := o }

/-- `smtc5list`: each element that lists the cell sets up its own additional
configuration, with its periodicity and offset and the duration of `smtc1`. -/
@[req "REQ-38331-5.5.2.10-006"]
def smtc5Setup (elements : List (List Nat × Nat × Nat)) (pci : Nat) (smtc1 : Smtc) :
    List Smtc :=
  (additionalSmtcs elements pci).map fun e => { smtc1 with periodicity := e.1, offset := e.2 }

/-- While an OD-SSB configuration is activated on an activated serving cell, the
`smtc6list` field with its identity applies. -/
@[req "REQ-38331-5.5.2.10-007"]
def odSsbSmtc (activeConfig : Option Nat) (servingActivated : Bool) (smtc6 : List Nat)
    (smtc1 : Nat) : Nat :=
  match activeConfig with
  | some k => if servingActivated then smtc6.getD k smtc1 else smtc1
  | none => smtc1

/-- `smtc7-SSBAdapt`: the indicated adaptive periodicity selects its field;
with no indication, or the serving periodicity, `smtc2` applies to the cells it
lists and `smtc1` to the others. -/
@[req "REQ-38331-5.5.2.10-008"]
def adaptSmtc (indicated : Option Nat) (smtc2 : List (List Nat × Nat)) (pci smtc1 : Nat)
    (smtc7 : List Nat) : Nat :=
  let base := (additionalSmtc smtc2 pci).getD smtc1
  match indicated with
  | some k => smtc7.getD k base
  | none => base

/-- What an SS/PBCH block is used for. -/
inductive SsbPurpose where
  | ssbRrm
  | csiRsRrm
  | sftd
  | odSsb
  deriving Repr, DecidableEq

/-- SS/PBCH blocks outside the SMTC occasion are not considered for RRM
measurements, except for SFTD and OD-SSB. -/
@[req "REQ-38331-5.5.2.10-009"]
def ssbConsidered (purpose : SsbPurpose) (inSmtcOccasion : Bool) : Bool :=
  inSmtcOccasion || purpose == .sftd || purpose == .odSsb

/-- The RMTC occasion starts at the first symbol of the subframe given by the
period (in ms) and the offset, configured or else chosen by the UE, and lasts
`duration` symbols. `t` is a symbol counted from SFN 0. -/
@[req "REQ-38331-5.5.2.10-010" "REQ-38331-5.5.2.10-011"]
def rssiConsidered (periodicity : Nat) (offset : Option Nat) (chosen symbolsPerSubframe duration
    t : Nat) : Bool :=
  decide ((t + (periodicity - offset.getD chosen % periodicity) * symbolsPerSubframe)
    % (periodicity * symbolsPerSubframe) < duration)

/-- The occasions repeat with the configured period. -/
theorem rssiConsidered_periodic (p : Nat) (o : Option Nat) (c sps d t : Nat) :
    rssiConsidered p o c sps d (t + p * sps) = rssiConsidered p o c sps d t := by
  simp only [rssiConsidered, Nat.add_right_comm t (p * sps), Nat.add_mod_right]

/-! ## Two `measConfig`s in NR-DC (5.5.1) -/

/-- The cell group a `measConfig` is associated with. -/
inductive MeasCg where
  | mcg
  | scg
  deriving Repr, DecidableEq

/-- How an `RRCReconfiguration` with a `measConfig` arrived. -/
inductive Arrival where
  | srb1
  | srb3
  /-- Inside an `RRCReconfiguration` (or `RRCResume`) received on SRB1. -/
  | embeddedInSrb1
  deriving Repr, DecidableEq

/-- The `measConfig` of the MCG comes on SRB1; that of the SCG on SRB3 or
embedded in a message of SRB1. -/
@[req "REQ-38331-5.5.1-034" "REQ-38331-5.5.1-035"]
def measConfigOf : Arrival → MeasCg
  | .srb1 => .mcg
  | .srb3 => .scg
  | .embeddedInSrb1 => .scg

/-! ## Examples -/

#guard gapStart 40 13 1 3
#guard t321Ms {} (.nr true) false = 16000
private def example1 : VarMeas :=
  { objects := [{ id := 1, rat := .eutra }], reports := [{ id := 2, type := .reportCgi true }] }

#guard (addModMeasId {} example1 ⟨3, 1, 2⟩).timers = [(3, .t321 200)]
#guard (removeObjects (addModMeasId {} example1 ⟨3, 1, 2⟩) [1]).timers = []

end FiveGLean.TS38331.MeasCfg
