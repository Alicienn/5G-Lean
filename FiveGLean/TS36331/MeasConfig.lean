/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clauses 5.5.2 and 5.5.6: the variable `VarMeasConfig`

A measurement identity links one measurement object (a frequency) to one
reporting configuration. The procedures below add, modify and remove these
three kinds of entries. The main result is that they never leave a measurement
identity pointing at a missing object or reporting configuration.

Objects and reporting configurations are reduced to their identity and an
abstract content; the contents of the NR or E-UTRA objects do not matter here.
-/

namespace FiveGLean.TS36331.Meas

/-- One entry of `measIdList`. -/
structure MeasId where
  id : Nat
  obj : Nat
  report : Nat
  deriving Repr, DecidableEq

/-- `VarMeasConfig` together with the identities that have a pending entry in
`VarMeasReportList`. -/
structure VarMeas where
  /-- `(measObjectId, content)`. -/
  objects : List (Nat × Nat) := []
  /-- `(reportConfigId, content)`. -/
  reports : List (Nat × Nat) := []
  ids : List MeasId := []
  reportList : List Nat := []
  deriving Repr, DecidableEq

def VarMeas.hasObject (v : VarMeas) (o : Nat) : Bool := v.objects.any (·.1 == o)
def VarMeas.hasReport (v : VarMeas) (r : Nat) : Bool := v.reports.any (·.1 == r)

/-- Every measurement identity refers to an existing object and reporting
configuration. -/
def VarMeas.Wf (v : VarMeas) : Prop :=
  ∀ m ∈ v.ids, v.hasObject m.obj = true ∧ v.hasReport m.report = true

/-- Remove the identities selected by `p`, with their report entries. -/
def VarMeas.dropIds (v : VarMeas) (p : MeasId → Bool) : VarMeas :=
  let gone := (v.ids.filter p).map (·.id)
  { v with ids := v.ids.filter (fun m => !p m),
           reportList := v.reportList.filter (fun i => !gone.contains i) }

/-- Measurement identity removal (clause 5.5.2.2). -/
@[req "REQ-36331-5.5.2.2-002" "REQ-36331-5.5.2.2-003"]
def VarMeas.removeId (v : VarMeas) (i : Nat) : VarMeas := v.dropIds (·.id == i)

/-- Measurement identity addition or modification (clause 5.5.2.3): replace or
add the entry and drop its pending report. A link to a missing object or
reporting configuration is refused; the network must not send it. -/
@[req "REQ-36331-5.5.2.3-002" "REQ-36331-5.5.2.3-003" "REQ-36331-5.5.2.3-004"]
def VarMeas.addModId (v : VarMeas) (m : MeasId) : VarMeas :=
  if v.hasObject m.obj && v.hasReport m.report then
    { v with ids := m :: v.ids.filter (·.id != m.id),
             reportList := v.reportList.filter (· != m.id) }
  else v

/-- Measurement object removal (clause 5.5.2.4): also remove every identity
that uses it. -/
@[req "REQ-36331-5.5.2.4-002" "REQ-36331-5.5.2.4-003" "REQ-36331-5.5.2.4-004"]
def VarMeas.removeObject (v : VarMeas) (o : Nat) : VarMeas :=
  { v.dropIds (·.obj == o) with objects := v.objects.filter (·.1 != o) }

/-- Measurement object addition or modification (clause 5.5.2.5). The content
stands for the fields other than the lists, which are updated entry by entry
(`MeasObjects.lean`). -/
@[req "REQ-36331-5.5.2.5-002"]
def VarMeas.addModObject (v : VarMeas) (o c : Nat) : VarMeas :=
  { v with objects := (o, c) :: v.objects.filter (·.1 != o) }

/-- Reporting configuration removal (clause 5.5.2.6): also remove every
identity that uses it. -/
@[req "REQ-36331-5.5.2.6-002" "REQ-36331-5.5.2.6-003" "REQ-36331-5.5.2.6-004"]
def VarMeas.removeReport (v : VarMeas) (r : Nat) : VarMeas :=
  { v.dropIds (·.report == r) with reports := v.reports.filter (·.1 != r) }

/-- Reporting configuration addition or modification (clause 5.5.2.7): the
pending reports of the identities that use it are dropped. -/
@[req "REQ-36331-5.5.2.7-002" "REQ-36331-5.5.2.7-003" "REQ-36331-5.5.2.7-005"]
def VarMeas.addModReport (v : VarMeas) (r c : Nat) : VarMeas :=
  let linked := (v.ids.filter (·.report == r)).map (·.id)
  { v with reports := (r, c) :: v.reports.filter (·.1 != r),
           reportList := v.reportList.filter (fun i => !linked.contains i) }

/-- The measurement part of one `measConfig`. -/
structure MeasConfig where
  objectsToRemove : List Nat := []
  objectsToAddMod : List (Nat × Nat) := []
  reportsToRemove : List Nat := []
  reportsToAddMod : List (Nat × Nat) := []
  idsToRemove : List Nat := []
  idsToAddMod : List MeasId := []
  deriving Repr, DecidableEq

/-- The measurement configuration procedure, in the order of clause 5.5.2.1:
objects, then reporting configurations, then identities. -/
@[req "REQ-36331-5.5.2.1-002" "REQ-36331-5.5.2.1-003" "REQ-36331-5.5.2.1-007"
  "REQ-36331-5.5.2.1-008"]
def VarMeas.configure (v : VarMeas) (c : MeasConfig) : VarMeas :=
  let v := c.objectsToRemove.foldl VarMeas.removeObject v
  let v := c.objectsToAddMod.foldl (fun v x => v.addModObject x.1 x.2) v
  let v := c.reportsToRemove.foldl VarMeas.removeReport v
  let v := c.reportsToAddMod.foldl (fun v x => v.addModReport x.1 x.2) v
  let v := c.idsToRemove.foldl VarMeas.removeId v
  c.idsToAddMod.foldl VarMeas.addModId v

/-- At handover or re-establishment (clause 5.5.6.1): pending reports are
removed; identities linked to the source primary frequency are moved to the
target primary frequency (and conversely) when the target has a measurement
object, and removed otherwise. -/
@[req "REQ-36331-5.5.6.1-002" "REQ-36331-5.5.6.1-003" "REQ-36331-5.5.6.1-004"
  "REQ-36331-5.5.6.1-005"]
def VarMeas.handover (v : VarMeas) (source target : Nat) : VarMeas :=
  let swap (m : MeasId) : MeasId :=
    if m.obj == source then { m with obj := target }
    else if m.obj == target then { m with obj := source }
    else m
  let v := if source == target then v
    else if v.hasObject target then { v with ids := v.ids.map swap }
    else v.dropIds (·.obj == source)
  { v with reportList := [] }

/-! ## Well-formedness is preserved -/

theorem wf_empty : ({} : VarMeas).Wf := by
  intro m h; cases h

theorem wf_dropIds (v : VarMeas) (p : MeasId → Bool) (h : v.Wf) : (v.dropIds p).Wf :=
  fun m hm => h m (List.mem_filter.mp hm).1

theorem wf_removeId (v : VarMeas) (i : Nat) (h : v.Wf) : (v.removeId i).Wf := wf_dropIds v _ h

theorem any_filter_ne (l : List (Nat × Nat)) (a b : Nat) (hab : a ≠ b)
    (h : l.any (·.1 == a) = true) : (l.filter (·.1 != b)).any (·.1 == a) = true := by
  rw [List.any_eq_true] at h ⊢
  obtain ⟨x, hx, ha⟩ := h
  have : x.1 = a := by simpa using ha
  exact ⟨x, List.mem_filter.mpr ⟨hx, by simp [this, hab]⟩, ha⟩

theorem any_replace (l : List (Nat × Nat)) (a o c : Nat) (h : l.any (·.1 == a) = true) :
    ((o, c) :: l.filter (·.1 != o)).any (·.1 == a) = true := by
  by_cases e : a = o
  · simp [e]
  · rw [List.any_cons, any_filter_ne l a o e h, Bool.or_true]

theorem wf_removeObject (v : VarMeas) (o : Nat) (h : v.Wf) : (v.removeObject o).Wf := by
  intro m hm
  have hm' := List.mem_filter.mp hm
  have hne : m.obj ≠ o := by simpa using hm'.2
  exact ⟨any_filter_ne _ _ _ hne (h m hm'.1).1, (h m hm'.1).2⟩

theorem wf_removeReport (v : VarMeas) (r : Nat) (h : v.Wf) : (v.removeReport r).Wf := by
  intro m hm
  have hm' := List.mem_filter.mp hm
  have hne : m.report ≠ r := by simpa using hm'.2
  exact ⟨(h m hm'.1).1, any_filter_ne _ _ _ hne (h m hm'.1).2⟩

theorem wf_addModObject (v : VarMeas) (o c : Nat) (h : v.Wf) : (v.addModObject o c).Wf :=
  fun m hm => ⟨any_replace _ _ _ _ (h m hm).1, (h m hm).2⟩

theorem wf_addModReport (v : VarMeas) (r c : Nat) (h : v.Wf) : (v.addModReport r c).Wf :=
  fun m hm => ⟨(h m hm).1, any_replace _ _ _ _ (h m hm).2⟩

theorem wf_addModId (v : VarMeas) (m : MeasId) (h : v.Wf) : (v.addModId m).Wf := by
  unfold VarMeas.addModId
  split
  · next hc =>
    rw [Bool.and_eq_true] at hc
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hc
    · exact h x (List.mem_filter.mp hx).1
  · exact h

theorem wf_foldl {α : Type} (f : VarMeas → α → VarMeas) (hf : ∀ v a, v.Wf → (f v a).Wf)
    (l : List α) (v : VarMeas) (h : v.Wf) : (l.foldl f v).Wf := by
  induction l generalizing v with
  | nil => exact h
  | cons a l ih => exact ih _ (hf v a h)

/-- Whatever `measConfig` the network sends, no measurement identity is left
dangling. -/
theorem wf_configure (v : VarMeas) (c : MeasConfig) (h : v.Wf) : (v.configure c).Wf := by
  unfold VarMeas.configure
  exact wf_foldl _ wf_addModId _ _ <| wf_foldl _ wf_removeId _ _ <|
    wf_foldl _ (fun v (x : Nat × Nat) => wf_addModReport v x.1 x.2) _ _ <| wf_foldl _ wf_removeReport _ _ <|
    wf_foldl _ (fun v (x : Nat × Nat) => wf_addModObject v x.1 x.2) _ _ <| wf_foldl _ wf_removeObject _ _ h

theorem wf_handover (v : VarMeas) (s t : Nat) (h : v.Wf) (hs : v.hasObject s = true) :
    (v.handover s t).Wf := by
  unfold VarMeas.handover
  show VarMeas.Wf (if _ then _ else _)
  split
  · exact h
  · split
    · next ht =>
      intro m hm
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
      split
      · exact ⟨ht, (h x hx).2⟩
      · split
        · exact ⟨hs, (h x hx).2⟩
        · exact h x hx
    · exact wf_dropIds v _ h

/-! ## Example: EN-DC measurement of an NR frequency (event B1) -/

/-- An E-UTRA object 1, an NR object 2 and a B1 reporting configuration 3. -/
def endcExample : VarMeas :=
  ({} : VarMeas).configure
    { objectsToAddMod := [(1, 0), (2, 1)], reportsToAddMod := [(3, 0)],
      idsToAddMod := [⟨1, 2, 3⟩] }

example : endcExample.ids = [⟨1, 2, 3⟩] := by decide

example : (endcExample.configure { objectsToRemove := [2] }).ids = [] := by decide

end FiveGLean.TS36331.Meas
