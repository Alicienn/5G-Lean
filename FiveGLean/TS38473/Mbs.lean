/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38473.Base

/-!
# MBS context management (TS 38.473 clause 8.14)

Broadcast and multicast contexts of the gNB-DU: setup with a result for every requested MRB,
modification, release, group paging and the distribution of F1-U resources.
-/

namespace FiveGLean.TS38473.Mbs

/-- The kind of MBS context. -/
inductive Kind where
  | broadcast
  | multicast
  deriving DecidableEq, Repr, Inhabited

/-- An MBS context of the gNB-DU. -/
structure Context where
  session : Nat
  kind : Kind
  mrbs : List Nat
  /-- Cells where MBS session resources are established. -/
  cells : List Nat
  /-- The MBS Service Area last received, if any. -/
  area : Option (List Nat) := none
  deriving DecidableEq, Repr, Inhabited

abbrev State := List Context

/-- The MRBs that a cell of the gNB-DU can serve. -/
abbrev Capable := Nat → Nat → Bool

/-- The served cells within the MBS Service Area; all of them without one. -/
def targetCells (served : List Nat) (area : Option (List Nat)) : List Nat :=
  match area with
  | some a => served.filter (a.contains ·)
  | none => served

theorem targetCells_served (served : List Nat) (area : Option (List Nat)) :
    ∀ c ∈ targetCells served area, c ∈ served := by
  intro c hc
  unfold targetCells at hc
  split at hc
  · exact (List.mem_filter.mp hc).1
  · exact hc

/-- The requested MRBs established in at least one cell. -/
def established (cap : Capable) (cells : List Nat) (mrbs : List Nat) : List Nat :=
  mrbs.filter fun m => cells.any fun c => cap c m

/-- The requested MRBs not established. -/
def failed (cap : Capable) (cells : List Nat) (mrbs : List Nat) : List Nat :=
  mrbs.filter fun m => !(cells.any fun c => cap c m)

/-- The result of a setup or modification: every requested MRB is reported once. -/
@[req "REQ-38473-8.14.1.2-002" "REQ-38473-8.14.6.2-002" "REQ-38473-8.14.4.2-001"
  "REQ-38473-8.14.9.2-001"]
theorem reported (cap : Capable) (cells mrbs : List Nat) (m : Nat) (h : m ∈ mrbs) :
    (m ∈ established cap cells mrbs ∧ m ∉ failed cap cells mrbs) ∨
      (m ∉ established cap cells mrbs ∧ m ∈ failed cap cells mrbs) := by
  cases hc : cells.any fun c => cap c m
  · refine Or.inr ⟨fun hm => ?_, List.mem_filter.mpr ⟨h, by simp [hc]⟩⟩
    have := (List.mem_filter.mp hm).2
    simp [hc] at this
  · refine Or.inl ⟨List.mem_filter.mpr ⟨h, hc⟩, fun hm => ?_⟩
    have := (List.mem_filter.mp hm).2
    simp [hc] at this

/-- The Broadcast MRB Setup List. -/
@[req "REQ-38473-8.14.1.2-003" "REQ-38473-8.14.6.2-003"]
def setupList (cap : Capable) (cells mrbs : List Nat) : List Nat := established cap cells mrbs

/-- The Failed To Be Setup List. -/
@[req "REQ-38473-8.14.1.2-004" "REQ-38473-8.14.6.2-004"]
def failedList (cap : Capable) (cells mrbs : List Nat) : List Nat := failed cap cells mrbs

/-- The cells where resources of the MRBs are established. -/
def areaScope (cap : Capable) (cells mrbs : List Nat) : List Nat :=
  cells.filter fun c => mrbs.any fun m => cap c m

theorem areaScope_cells (cap : Capable) (cells mrbs : List Nat) :
    ∀ c ∈ areaScope cap cells mrbs, c ∈ cells ∧ ∃ m ∈ mrbs, cap c m = true := by
  intro c hc
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hc
  exact ⟨h1, by simpa using h2⟩

/-- The Broadcast Area Scope IE of a setup response: present when the request had an MBS
Service Area, or when not every served cell got resources. -/
@[req "REQ-38473-8.14.1.2-006"]
def scopeInSetup (area : Option (List Nat)) (served cells : List Nat) : Option (List Nat) :=
  if area.isSome || served.any (fun c => !cells.contains c) then some cells else none

/-- Without a Service Area, the scope is left out only when all served cells have the
resources. -/
theorem scopeInSetup_none (served cells : List Nat)
    (h : scopeInSetup none served cells = none) : ∀ c ∈ served, c ∈ cells := by
  intro c hc
  unfold scopeInSetup at h
  split at h
  · cases h
  · rename_i hn
    simp only [Option.isSome_none, Bool.false_or, List.any_eq_true, not_exists, not_and] at hn
    simpa using hn c hc

/-- A context setup fails when not one MRB can be established in any cell. The resources are
in served cells of the MBS Service Area. -/
@[req "REQ-38473-8.14.1.3-001" "REQ-38473-8.14.6.3-001"]
def setup (cap : Capable) (served : List Nat) (area : Option (List Nat)) (session : Nat)
    (kind : Kind) (mrbs : List Nat) : Except String Context :=
  let cells := targetCells served area
  if (established cap cells mrbs).isEmpty then .error "MBS session context not established"
  else .ok { session, kind, mrbs := established cap cells mrbs,
             cells := areaScope cap cells mrbs, area }

theorem setup_ok_nonempty (cap : Capable) (served : List Nat) (area : Option (List Nat))
    (s : Nat) (k : Kind) (mrbs : List Nat) (c : Context)
    (h : setup cap served area s k mrbs = .ok c) : c.mrbs ≠ [] := by
  unfold setup at h
  simp only at h
  split at h
  · cases h
  · rename_i hn
    cases h
    simpa using hn

/-- A context set up with an MBS Service Area has resources in served cells of that area
only. -/
theorem setup_in_area (cap : Capable) (served a : List Nat) (s : Nat) (k : Kind)
    (mrbs : List Nat) (c : Context) (h : setup cap served (some a) s k mrbs = .ok c) :
    ∀ x ∈ c.cells, x ∈ served ∧ x ∈ a := by
  unfold setup at h
  simp only at h
  split at h
  · cases h
  · cases h
    intro x hx
    have := (areaScope_cells cap _ mrbs x hx).1
    obtain ⟨h1, h2⟩ := List.mem_filter.mp this
    exact ⟨h1, by simpa using h2⟩

/-- A MODIFICATION REQUEST of an MBS context. -/
structure Modification where
  toSetup : List Nat := []
  toModify : List Nat := []
  toRelease : List Nat := []
  area : Option (List Nat) := none
  deriving DecidableEq, Repr, Inhabited

/-- The MRBs that stay. -/
def keptMrbs (c : Context) (m : Modification) : List Nat :=
  c.mrbs.filter fun x => !m.toRelease.contains x

/-- With a new MBS Service Area the resources follow it: released in the cells outside,
established in the cells that enter it. Without one the cells stay. -/
@[req "REQ-38473-8.14.4.2-010"]
def cellsAfter (cap : Capable) (served : List Nat) (c : Context) (m : Modification) :
    List Nat :=
  match m.area with
  | some a => areaScope cap (targetCells served (some a)) (keptMrbs c m ++ m.toSetup)
  | none => c.cells

/-- The context once an accepted modification is performed. -/
def applyModification (cap : Capable) (served : List Nat) (c : Context) (m : Modification) :
    Context :=
  let cells := cellsAfter cap served c m
  { c with
    mrbs := (keptMrbs c m).filter (fun x => !m.toSetup.contains x) ++
      established cap cells m.toSetup,
    cells := cells,
    area := m.area.or c.area }

/-- Whether something can be performed even when no requested MRB can be established or
modified. -/
def Modification.hasOtherChange (m : Modification) : Bool :=
  !m.toRelease.isEmpty || m.area.isSome

/-- A modification sets up the requested new MRBs, modifies and releases the listed ones and
moves to a new Service Area; it fails only when none of this can be performed. The response
carries the Area Scope when the area was given or the cells changed. -/
@[req "REQ-38473-8.14.4.2-002" "REQ-38473-8.14.9.2-002" "REQ-38473-8.14.4.3-001"
  "REQ-38473-8.14.9.3-001"]
def modify (cap : Capable) (served : List Nat) (c : Context) (m : Modification) :
    Except String (Context × Option (List Nat)) :=
  let cells := cellsAfter cap served c m
  if !(m.toSetup ++ m.toModify).isEmpty &&
      (established cap cells (m.toSetup ++ m.toModify)).isEmpty && !m.hasOtherChange then
    .error "no requested modification can be performed"
  else .ok (applyModification cap served c m,
    if m.area.isSome || cells != c.cells then some cells else none)

theorem modify_ok (cap : Capable) (served : List Nat) (c c' : Context) (m : Modification)
    (sc : Option (List Nat)) (h : modify cap served c m = .ok (c', sc)) :
    c' = applyModification cap served c m := by
  unfold modify at h
  simp only at h
  split at h
  · cases h
  · cases h
    rfl

/-- After a modification with an MBS Service Area, the resources are in served cells of that
area only. -/
theorem modify_in_area (cap : Capable) (served : List Nat) (c c' : Context) (m : Modification)
    (sc : Option (List Nat)) (a : List Nat) (ha : m.area = some a)
    (h : modify cap served c m = .ok (c', sc)) : ∀ x ∈ c'.cells, x ∈ served ∧ x ∈ a := by
  rw [modify_ok cap served c c' m sc h]
  intro x hx
  simp only [applyModification, cellsAfter, ha] at hx
  have := (areaScope_cells cap _ _ x hx).1
  obtain ⟨h1, h2⟩ := List.mem_filter.mp this
  exact ⟨h1, by simpa using h2⟩

/-- A released MRB is gone, unless the same request sets it up again. -/
theorem modify_releases (cap : Capable) (served : List Nat) (c c' : Context)
    (m : Modification) (sc : Option (List Nat)) (h : modify cap served c m = .ok (c', sc))
    (x : Nat) (hx : x ∈ m.toRelease) (hn : x ∉ m.toSetup) : x ∉ c'.mrbs := by
  rw [modify_ok cap served c c' m sc h]
  simp only [applyModification, List.mem_append, not_or]
  refine ⟨fun hm => ?_, fun hm => hn (List.mem_filter.mp hm).1⟩
  have := (List.mem_filter.mp (List.mem_filter.mp hm).1).2
  simp [hx] at this

@[req "REQ-38473-8.14.4.2-003" "REQ-38473-8.14.4.2-004" "REQ-38473-8.14.9.2-003"
  "REQ-38473-8.14.9.2-004"]
def modifySetupLists (cap : Capable) (c : Context) (toSetup : List Nat) :
    List Nat × List Nat := (setupList cap c.cells toSetup, failedList cap c.cells toSetup)

/-- The MRBs to be modified are updated and reported as modified or failed. -/
@[req "REQ-38473-8.14.4.2-006" "REQ-38473-8.14.4.2-007" "REQ-38473-8.14.4.2-008"]
def modifiedLists (cap : Capable) (c : Context) (toModify : List Nat) :
    List Nat × List Nat :=
  (established cap c.cells toModify, failed cap c.cells toModify)

@[req "REQ-38473-8.14.9.2-006" "REQ-38473-8.14.9.2-007" "REQ-38473-8.14.9.2-008"]
def modifiedListsMulticast (cap : Capable) (c : Context) (toModify : List Nat) :
    List Nat × List Nat := modifiedLists cap c toModify

/-- The release of a context removes all its signalling and user data resources and is
answered with a Release Complete. -/
@[req "REQ-38473-8.14.2.2-001" "REQ-38473-8.14.7.2-001"]
def release (s : State) (session : Nat) : State × Bool :=
  (List.filter (·.session != session) s, true)

theorem release_gone (s : State) (session : Nat) :
    ∀ c ∈ (release s session).1, c.session ≠ session := by
  intro c hc
  have := (List.mem_filter.mp hc).2
  simpa using this

/-! ## Group paging and F1-U distribution -/

/-- The served cells of the PLMN of the MBS Session ID. -/
def plmnCells (served : List (Nat × Nat)) (plmn : Nat) : List Nat :=
  (served.filter (·.2 == plmn)).map (·.1)

/-- The cells paged for an MBS session: all served cells of the indicated PLMN, or those
among them in the MC Paging Cell List when it is given and supported. -/
@[req "REQ-38473-8.14.5.2-001" "REQ-38473-8.14.5.2-005"]
def pagingCells (served : List (Nat × Nat)) (plmn : Nat) (list : Option (List Nat))
    (listSupported : Bool := true) : List Nat :=
  match list with
  | some cells =>
    if listSupported then (plmnCells served plmn).filter (cells.contains ·)
    else plmnCells served plmn
  | none => plmnCells served plmn

theorem plmnCells_served (served : List (Nat × Nat)) (plmn : Nat) :
    ∀ c ∈ plmnCells served plmn, (c, plmn) ∈ served := by
  intro c hc
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
  have : x.2 = plmn := by simpa using h2
  rw [← this]
  exact h1

/-- Paging never goes to a cell that the gNB-DU does not serve for the PLMN. -/
theorem pagingCells_plmn (served : List (Nat × Nat)) (plmn : Nat) (list : Option (List Nat))
    (b : Bool) : ∀ c ∈ pagingCells served plmn list b, (c, plmn) ∈ served := by
  intro c hc
  unfold pagingCells at hc
  split at hc
  · split at hc
    · exact plmnCells_served served plmn c (List.mem_filter.mp hc).1
    · exact plmnCells_served served plmn c hc
  · exact plmnCells_served served plmn c hc

-- see AMB-3847301
/-- F1-U resources of a distribution: the gNB-CU allocates them and answers, or fails the
context setup when it cannot. -/
@[req "REQ-38473-8.14.10.2-002" "REQ-38473-8.14.10.3-001"]
def allocateF1U (able : Bool) : Except String Unit :=
  if able then .ok () else .error "requested resources not available"

/-- A multicast F1-U distribution: its signalling and user data transport resources. -/
structure Distribution where
  id : Nat
  tunnels : List Nat := []
  deriving DecidableEq, Repr, Inhabited

/-- The release of a multicast distribution releases all its signalling and user data
transport resources and is answered with a Complete. -/
@[req "REQ-38473-8.14.11.2-001"]
def releaseDistribution (s : List Distribution) (id : Nat) : List Distribution × Bool :=
  (List.filter (·.id != id) s, true)

theorem releaseDistribution_gone (s : List Distribution) (id : Nat) :
    ∀ d ∈ (releaseDistribution s id).1, d.id ≠ id := by
  intro d hd
  have := (List.mem_filter.mp hd).2
  simpa using this

/-- The gNB-CU answers a Multicast Context Notification with a Confirm, or a Refuse when it
cannot execute the requested functions. -/
@[req "REQ-38473-8.14.12.2-002" "REQ-38473-8.14.12.3-001"]
def notification (able : Bool) : Bool := able

/-- The gNB-DU refuses a Multicast Common Configuration that it cannot execute. -/
@[req "REQ-38473-8.14.13.3-001"]
def commonConfiguration (able : Bool) : Except String Unit :=
  if able then .ok () else .error "requested functions not executable"

end FiveGLean.TS38473.Mbs
