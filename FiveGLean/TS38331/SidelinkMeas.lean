/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.8.10: sidelink measurements

The measurement configuration that a peer UE gives over PC5-RRC
(`VarMeasConfigSL`), the events S1 and S2, the life of a reporting entry and
the measurement report.

`Wf` states that the stored identities and report entries refer to stored
objects and configurations; every procedure keeps it.

Measurements and thresholds are integers in units of 0.5 dB.
-/

namespace FiveGLean.TS38331.SlMeas

open FiveGLean.Spec

structure MeasId where
  id : Nat
  object : Nat
  report : Nat
  deriving Repr, DecidableEq

structure ReportEntry where
  measId : Nat
  numberSent : Nat := 0
  frequencies : List Nat := []
  timerRunning : Bool := false
  deriving Repr, DecidableEq

structure VarMeas where
  objects : List Nat := []
  reports : List Nat := []
  ids : List MeasId := []
  entries : List ReportEntry := []
  /-- The stored `sl-QuantityConfig`, as the filter coefficient. -/
  filterCoefficient : Nat := 4
  deriving Repr

/-- Identities refer to stored objects and configurations, and report entries
to stored identities. -/
structure VarMeas.Wf (v : VarMeas) : Prop where
  object : ∀ m ∈ v.ids, m.object ∈ v.objects
  report : ∀ m ∈ v.ids, m.report ∈ v.reports
  entry : ∀ e ∈ v.entries, ∃ m ∈ v.ids, m.id = e.measId

theorem wf_empty : ({} : VarMeas).Wf := ⟨by simp, by simp, by simp⟩

/-- Drop the identities selected by `p` and their report entries (with their
periodical reporting timers). -/
def dropIds (v : VarMeas) (p : MeasId → Bool) : VarMeas :=
  { v with
    ids := v.ids.filter (fun m => !p m),
    entries := v.entries.filter fun e => !(v.ids.any fun m => p m && m.id == e.measId) }

/-- Entries of the dropped identities go with them, so consistency holds. -/
theorem wf_dropIds (v : VarMeas) (p : MeasId → Bool) (h : v.Wf) : (dropIds v p).Wf := by
  refine ⟨fun m hm => h.object m (List.mem_filter.mp hm).1,
    fun m hm => h.report m (List.mem_filter.mp hm).1, fun e he => ?_⟩
  obtain ⟨he, hn⟩ := List.mem_filter.mp he
  obtain ⟨m, hm, hid⟩ := h.entry e he
  refine ⟨m, List.mem_filter.mpr ⟨hm, ?_⟩, hid⟩
  cases hp : p m with
  | false => rfl
  | true =>
    have : (v.ids.any fun m => p m && m.id == e.measId) = true :=
      List.any_eq_true.mpr ⟨m, hm, by simp [hp, hid]⟩
    simp [this] at hn

@[req "REQ-38331-5.8.10.2.2-002" "REQ-38331-5.8.10.2.2-003" "REQ-38331-5.8.10.2.2-004"]
def removeIds (v : VarMeas) (remove : List Nat) : VarMeas :=
  dropIds v fun m => remove.contains m.id

/-- Dropped identities leave no report entry, so their periodical timer and
information are gone. -/
@[req "REQ-38331-5.8.10.2.3-005" "REQ-38331-5.8.10.2.4-005" "REQ-38331-5.8.10.2.6-005"]
theorem dropped_leave_no_entry (v : VarMeas) (p : MeasId → Bool) :
    ∀ e ∈ (dropIds v p).entries, ∀ m ∈ v.ids, p m = true → m.id ≠ e.measId := by
  intro e he m hm hp h
  have k := (List.mem_filter.mp he).2
  simp only [Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and] at k
  exact k m hm hp h

/-- Replace or add the entry; its report entry starts over. -/
@[req "REQ-38331-5.8.10.2.3-002" "REQ-38331-5.8.10.2.3-003" "REQ-38331-5.8.10.2.3-004"]
def addId (v : VarMeas) (m : MeasId) : VarMeas :=
  let v' := dropIds v fun x => x.id == m.id
  if v.objects.contains m.object && v.reports.contains m.report then
    { v' with ids := m :: v'.ids }
  else v'

theorem wf_addId (v : VarMeas) (m : MeasId) (h : v.Wf) : (addId v m).Wf := by
  have h' := wf_dropIds v (fun x => x.id == m.id) h
  unfold addId
  dsimp only
  split
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun e he => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · simpa [dropIds] using hc.1
      · exact h'.object x hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · simpa [dropIds] using hc.2
      · exact h'.report x hx
    · obtain ⟨x, hx, hid⟩ := h'.entry e he
      exact ⟨x, List.mem_cons_of_mem _ hx, hid⟩
  · exact h'

@[req "REQ-38331-5.8.10.2.4-002" "REQ-38331-5.8.10.2.4-003" "REQ-38331-5.8.10.2.4-004"]
def removeObject (v : VarMeas) (o : Nat) : VarMeas :=
  let v' := dropIds v fun m => m.object == o
  { v' with objects := v'.objects.filter (· != o) }

theorem wf_removeObject (v : VarMeas) (o : Nat) (h : v.Wf) : (removeObject v o).Wf := by
  have h' := wf_dropIds v (fun m => m.object == o) h
  refine ⟨fun m hm => ?_, h'.report, h'.entry⟩
  refine List.mem_filter.mpr ⟨h'.object m hm, ?_⟩
  have := (List.mem_filter.mp hm).2
  simpa using this

@[req "REQ-38331-5.8.10.2.6-002" "REQ-38331-5.8.10.2.6-003" "REQ-38331-5.8.10.2.6-004"]
def removeReport (v : VarMeas) (r : Nat) : VarMeas :=
  let v' := dropIds v fun m => m.report == r
  { v' with reports := v'.reports.filter (· != r) }

theorem wf_removeReport (v : VarMeas) (r : Nat) (h : v.Wf) : (removeReport v r).Wf := by
  have h' := wf_dropIds v (fun m => m.report == r) h
  refine ⟨h'.object, fun m hm => ?_, h'.entry⟩
  refine List.mem_filter.mpr ⟨h'.report m hm, ?_⟩
  have := (List.mem_filter.mp hm).2
  simpa using this

/-- Reset the report entries of the identities selected by `p`. -/
def resetEntries (v : VarMeas) (p : MeasId → Bool) : VarMeas :=
  { v with entries := v.entries.filter fun e => !(v.ids.any fun m => p m && m.id == e.measId) }

theorem wf_resetEntries (v : VarMeas) (p : MeasId → Bool) (h : v.Wf) : (resetEntries v p).Wf :=
  ⟨h.object, h.report, fun e he => h.entry e (List.mem_filter.mp he).1⟩

@[req "REQ-38331-5.8.10.2.5-002" "REQ-38331-5.8.10.2.5-003" "REQ-38331-5.8.10.2.5-005"]
def addObject (v : VarMeas) (o : Nat) : VarMeas :=
  let v' := resetEntries v fun m => m.object == o
  if v.objects.contains o then v' else { v' with objects := o :: v'.objects }

theorem wf_addObject (v : VarMeas) (o : Nat) (h : v.Wf) : (addObject v o).Wf := by
  have h' := wf_resetEntries v (fun m => m.object == o) h
  unfold addObject
  dsimp only
  split
  · exact h'
  · exact ⟨fun m hm => List.mem_cons_of_mem _ (h'.object m hm), h'.report, h'.entry⟩

@[req "REQ-38331-5.8.10.2.7-003" "REQ-38331-5.8.10.2.7-004" "REQ-38331-5.8.10.2.7-005"]
def addReport (v : VarMeas) (r : Nat) : VarMeas :=
  let v' := resetEntries v fun m => m.report == r
  if v.reports.contains r then v' else { v' with reports := r :: v'.reports }

theorem wf_addReport (v : VarMeas) (r : Nat) (h : v.Wf) : (addReport v r).Wf := by
  have h' := wf_resetEntries v (fun m => m.report == r) h
  unfold addReport
  dsimp only
  split
  · exact h'
  · exact ⟨h'.object, fun m hm => List.mem_cons_of_mem _ (h'.report m hm), h'.entry⟩

/-- A new quantity configuration replaces the stored one and restarts every
evaluation. -/
@[req "REQ-38331-5.8.10.2.8-002" "REQ-38331-5.8.10.2.8-003" "REQ-38331-5.8.10.2.8-004"]
def setQuantity (v : VarMeas) (coefficient : Nat) : VarMeas :=
  { resetEntries v fun _ => true with filterCoefficient := coefficient }

/-- The parts of a received `sl-MeasConfig`. -/
structure Received where
  removeObjects : List Nat := []
  addObjects : List Nat := []
  removeReports : List Nat := []
  addReports : List Nat := []
  quantity : Option Nat := none
  removeIds : List Nat := []
  addIds : List MeasId := []

/-- Removals and additions of objects and configurations first, identities
last. -/
@[req "REQ-38331-5.8.10.2.1-002" "REQ-38331-5.8.10.2.1-003" "REQ-38331-5.8.10.2.1-004"]
def configureObjects (v : VarMeas) (r : Received) : VarMeas :=
  r.addReports.foldl addReport
    (r.removeReports.foldl removeReport
      (r.addObjects.foldl addObject (r.removeObjects.foldl removeObject v)))

@[req "REQ-38331-5.8.10.2.1-005" "REQ-38331-5.8.10.2.1-006" "REQ-38331-5.8.10.2.1-007"
  "REQ-38331-5.8.10.2.1-008"]
def configure (v : VarMeas) (r : Received) : VarMeas :=
  let v := configureObjects v r
  let v := match r.quantity with
    | some q => setQuantity v q
    | none => v
  r.addIds.foldl addId (removeIds v r.removeIds)

private theorem wf_foldl {α : Type} (f : VarMeas → α → VarMeas)
    (hf : ∀ v a, v.Wf → (f v a).Wf) (l : List α) (v : VarMeas) (h : v.Wf) : (l.foldl f v).Wf := by
  induction l generalizing v with
  | nil => exact h
  | cons a l ih => exact ih _ (hf v a h)

/-- A whole received configuration keeps the variable consistent. -/
theorem wf_configure (v : VarMeas) (r : Received) (h : v.Wf) : (configure v r).Wf := by
  have h1 : (configureObjects v r).Wf :=
    wf_foldl _ wf_addReport _ _ (wf_foldl _ wf_removeReport _ _
      (wf_foldl _ wf_addObject _ _ (wf_foldl _ wf_removeObject _ _ h)))
  unfold configure
  dsimp only
  refine wf_foldl _ wf_addId _ _ (wf_dropIds _ _ ?_)
  split
  · have k := wf_resetEntries (configureObjects v r) (fun _ => true) h1
    exact ⟨k.object, k.report, k.entry⟩
  · exact h1

/-! ## Derivation of results (5.8.10.3) -/

inductive RsType where
  | dmrs
  | slPrs
  deriving Repr, DecidableEq

/-- The results derived for a measurement identity: the trigger quantity and
each report quantity, on the reference signal of the measurement object. -/
@[req "REQ-38331-5.8.10.3.1-003" "REQ-38331-5.8.10.3.1-004"]
def quantitiesToDerive (rs : RsType) (trigger : Nat) (reportQuantities : List Nat) :
    List (Nat × RsType) :=
  (if reportQuantities.contains trigger then reportQuantities
    else trigger :: reportQuantities).map fun q => (q, rs)

theorem trigger_is_derived (rs : RsType) (t : Nat) (l : List Nat) :
    (t, rs) ∈ quantitiesToDerive rs t l := by
  unfold quantitiesToDerive
  split
  next h => exact List.mem_map.mpr ⟨t, List.contains_iff_mem.mp h, rfl⟩
  next => exact List.mem_map.mpr ⟨t, List.mem_cons_self, rfl⟩

/-- The quantity is filtered in layer 3 after it is measured. -/
@[req "REQ-38331-5.8.10.3.2-004"]
def filtered (l3 : Int → Int → Int) (previous : Option Int) (measured : Int) : Int :=
  match previous with
  | some p => l3 p measured
  | none => measured

/-! ## Events S1 and S2 (5.8.10.4.2, 5.8.10.4.3) -/

@[req "REQ-38331-5.8.10.4.2-002"]
def s1Enter (ms hys thresh : Int) : Bool := decide (ms - hys > thresh)

@[req "REQ-38331-5.8.10.4.2-003"]
def s1Leave (ms hys thresh : Int) : Bool := decide (ms + hys < thresh)

@[req "REQ-38331-5.8.10.4.3-002"]
def s2Enter (ms hys thresh : Int) : Bool := decide (ms + hys < thresh)

@[req "REQ-38331-5.8.10.4.3-003"]
def s2Leave (ms hys thresh : Int) : Bool := decide (ms - hys > thresh)

/-- With a non-negative hysteresis a measurement never satisfies both the
entering and the leaving condition. -/
theorem s_events_exclusive (ms hys thresh : Int) (h : 0 ≤ hys) :
    ¬(s1Enter ms hys thresh = true ∧ s1Leave ms hys thresh = true) ∧
      ¬(s2Enter ms hys thresh = true ∧ s2Leave ms hys thresh = true) := by
  simp only [s1Enter, s1Leave, s2Enter, s2Leave, decide_eq_true_eq]
  omega

/-! ## Reporting entries (5.8.10.4.1) -/

/-- The first fulfilment creates the entry; a further frequency joins it. Both
restart the count of reports and initiate the reporting procedure. -/
@[req "REQ-38331-5.8.10.4.1-002" "REQ-38331-5.8.10.4.1-003" "REQ-38331-5.8.10.4.1-004"
  "REQ-38331-5.8.10.4.1-005"]
def enter (e : Option ReportEntry) (measId frequency : Nat) : ReportEntry × Bool :=
  match e with
  | none => ({ measId, numberSent := 0, frequencies := [frequency] }, true)
  | some e => ({ e with numberSent := 0, frequencies := frequency :: e.frequencies }, true)

@[req "REQ-38331-5.8.10.4.1-006" "REQ-38331-5.8.10.4.1-007" "REQ-38331-5.8.10.4.1-008"]
theorem enter_initiates_fresh (e : Option ReportEntry) (i f : Nat) :
    (enter e i f).1.numberSent = 0 ∧ f ∈ (enter e i f).1.frequencies ∧ (enter e i f).2 = true := by
  cases e <;> simp [enter]

/-- Leaving removes the frequency; a report follows with `sl-ReportOnLeave`,
and the entry goes when no frequency is left. -/
@[req "REQ-38331-5.8.10.4.1-009" "REQ-38331-5.8.10.4.1-010" "REQ-38331-5.8.10.4.1-011"
  "REQ-38331-5.8.10.4.1-012"]
def leave (e : ReportEntry) (frequency : Nat) (reportOnLeave : Bool) :
    Option ReportEntry × Bool :=
  let rest := e.frequencies.filter (· != frequency)
  (if rest.isEmpty then none else some { e with frequencies := rest }, reportOnLeave)

theorem leave_removes_frequency (e e' : ReportEntry) (f : Nat) (r : Bool)
    (h : (leave e f r).1 = some e') : f ∉ e'.frequencies ∧ e'.frequencies ≠ [] := by
  unfold leave at h
  dsimp only at h
  split at h
  · contradiction
  · cases h
    refine ⟨by simp, ?_⟩
    rename_i hr
    simpa using hr

/-- A periodical report starts an entry and initiates the reporting
procedure. -/
@[req "REQ-38331-5.8.10.4.1-013" "REQ-38331-5.8.10.4.1-014" "REQ-38331-5.8.10.4.1-015"]
def periodic (measId : Nat) (frequency : Nat) : ReportEntry × Bool :=
  ({ measId, numberSent := 0, frequencies := [frequency] }, true)

/-! ## The measurement report (5.8.10.5.1) -/

structure Report where
  measId : Nat
  resultDmrs : Option Int := none
  resultSlPrs : Option Int := none
  deriving Repr, DecidableEq

@[req "REQ-38331-5.8.10.5.1-002" "REQ-38331-5.8.10.5.1-003" "REQ-38331-5.8.10.5.1-004"]
def report (measId : Nat) (rs : RsType) (value : Int) : Report :=
  match rs with
  | .dmrs => { measId, resultDmrs := some value }
  | .slPrs => { measId, resultSlPrs := some value }

theorem report_has_one_result (i : Nat) (rs : RsType) (v : Int) :
    (report i rs v).resultDmrs.isSome ≠ (report i rs v).resultSlPrs.isSome := by
  cases rs <;> simp [report]

/-- After a report: count it, restart the timer while reports remain, and
drop a periodical measurement (entry and identity) when they are used up. -/
structure After where
  entry : Option ReportEntry
  keepId : Bool
  deriving Repr, DecidableEq

@[req "REQ-38331-5.8.10.5.1-005" "REQ-38331-5.8.10.5.1-006" "REQ-38331-5.8.10.5.1-007"
  "REQ-38331-5.8.10.5.1-008"]
def afterReport (e : ReportEntry) (amount : Nat) (isPeriodic : Bool) : After :=
  let e := { e with numberSent := e.numberSent + 1, timerRunning := false }
  if e.numberSent < amount then ⟨some { e with timerRunning := true }, true⟩
  else if isPeriodic then ⟨none, false⟩ else ⟨some e, true⟩

/-- The last periodical report removes the entry and the identity. -/
@[req "REQ-38331-5.8.10.5.1-009"]
theorem last_periodical_drops_identity (e : ReportEntry) (amount : Nat)
    (h : amount ≤ e.numberSent + 1) :
    (afterReport e amount true).entry = none ∧ (afterReport e amount true).keepId = false := by
  simp [afterReport, Nat.not_lt.mpr h]

/-- The periodical timer only runs while reports remain to be sent. -/
theorem timer_only_while_reports_remain (e : ReportEntry) (n : Nat) (p : Bool) (e' : ReportEntry)
    (h : (afterReport e n p).entry = some e') (ht : e'.timerRunning = true) : e'.numberSent < n := by
  unfold afterReport at h
  dsimp only at h
  split at h
  · cases h
    assumption
  · split at h
    · contradiction
    · cases h
      contradiction

/-! ## Examples -/

#guard s1Enter 10 2 7
#guard !s1Enter 9 2 7
#guard (afterReport { measId := 1, numberSent := 0 } 1 true).entry = none
#guard (removeObject (addId (addReport (addObject {} 1) 2) ⟨3, 1, 2⟩) 1).ids = []

end FiveGLean.TS38331.SlMeas
