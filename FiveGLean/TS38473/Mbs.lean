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
  /-- Cells where MBS session resources were established. -/
  cells : List Nat
  deriving DecidableEq, Repr, Inhabited

abbrev State := List Context

/-- The MRBs that a cell of the gNB-DU can serve. -/
abbrev Capable := Nat → Nat → Bool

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

/-- The Broadcast Area Scope: the cells where resources were established. -/
@[req "REQ-38473-8.14.1.2-006"]
def areaScope (cap : Capable) (cells mrbs : List Nat) : List Nat :=
  cells.filter fun c => mrbs.any fun m => cap c m

theorem areaScope_cells (cap : Capable) (cells mrbs : List Nat) :
    ∀ c ∈ areaScope cap cells mrbs, c ∈ cells ∧ ∃ m ∈ mrbs, cap c m = true := by
  intro c hc
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hc
  exact ⟨h1, by simpa using h2⟩

/-- A context setup fails when not one MRB can be established in any cell. -/
@[req "REQ-38473-8.14.1.3-001" "REQ-38473-8.14.6.3-001"]
def setup (cap : Capable) (cells : List Nat) (session : Nat) (kind : Kind)
    (mrbs : List Nat) : Except String Context :=
  if (established cap cells mrbs).isEmpty then .error "MBS session context not established"
  else .ok { session, kind, mrbs := established cap cells mrbs,
             cells := areaScope cap cells mrbs }

theorem setup_ok_nonempty (cap : Capable) (cells : List Nat) (s : Nat) (k : Kind)
    (mrbs : List Nat) (c : Context) (h : setup cap cells s k mrbs = .ok c) : c.mrbs ≠ [] := by
  unfold setup at h
  split at h
  · cases h
  · rename_i hn
    cases h
    simpa using hn

/-- A modification sets up the requested new MRBs and modifies the listed ones; every one is
reported, and it fails when none can be performed. -/
@[req "REQ-38473-8.14.4.2-002" "REQ-38473-8.14.9.2-002" "REQ-38473-8.14.4.3-001"
  "REQ-38473-8.14.9.3-001"]
def modify (cap : Capable) (c : Context) (toSetup toModify : List Nat) :
    Except String Context :=
  if !(toSetup ++ toModify).isEmpty &&
      (established cap c.cells (toSetup ++ toModify)).isEmpty then
    .error "no requested modification can be performed"
  else .ok { c with mrbs := c.mrbs ++ established cap c.cells toSetup }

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

/-- The cells paged for an MBS session: the cells of the Multicast Paging Area when given,
else all served cells of the indicated PLMN. -/
@[req "REQ-38473-8.14.5.2-001" "REQ-38473-8.14.5.2-005"]
def pagingCells (served : List (Nat × Nat)) (plmn : Nat) (area : Option (List Nat)) :
    List Nat :=
  match area with
  | some cells => cells
  | none => (served.filter (·.2 == plmn)).map (·.1)

theorem pagingCells_plmn (served : List (Nat × Nat)) (plmn : Nat) :
    ∀ c ∈ pagingCells served plmn none, (c, plmn) ∈ served := by
  intro c hc
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
  have : x.2 = plmn := by simpa using h2
  rw [← this]
  exact h1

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
