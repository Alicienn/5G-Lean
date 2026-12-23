/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.Cause
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Subperm

/-!
# Bearer life cycle of one UE at a gateway (clause 7.2)

The PDN connections of a UE, each with its default bearer and dedicated
bearers, identified by EPS Bearer IDs, and the effect of Create Session, Create
Bearer, Delete Bearer and Delete Session on them. A PDN connection is named by
the identity of its default bearer (the Linked EPS Bearer ID, LBI). A Create
Session Request whose default bearer identity is already in use first releases
what it collides with (clause 7.2.1).

The main results: every sequence of these operations keeps the identities
unique and in range, so a UE never holds more than 15 bearers, and a dedicated
bearer never outlives its PDN connection.
-/

namespace FiveGLean.TS29274.Lifecycle

open FiveGLean.Spec FiveGLean.TS29274

/-- A PDN connection: its default bearer and its dedicated bearers. -/
structure PdnConnection where
  lbi : Nat
  dedicated : List Nat := []
  deriving DecidableEq, Repr

/-- The bearer identities of a connection. -/
def PdnConnection.ebis (c : PdnConnection) : List Nat := c.lbi :: c.dedicated

/-- The connections of one UE. -/
abbrev Ue := List PdnConnection

/-- Every bearer identity in use. -/
def ebis (u : Ue) : List Nat := u.flatMap PdnConnection.ebis

/-- A valid EPS Bearer ID. -/
def validEbi (e : Nat) : Bool := decide (1 ≤ e) && decide (e ≤ 15)

/-- Identities are unique over the whole UE and in range. -/
def Wf (u : Ue) : Prop := (ebis u).Nodup ∧ ∀ e ∈ ebis u, validEbi e = true

/-- Whether `lbi` names a PDN connection. -/
def hasConnection (u : Ue) (lbi : Nat) : Bool := u.any (·.lbi == lbi)

/-- Release every bearer of the connection named `lbi`. -/
def releaseConnection (u : Ue) (lbi : Nat) : Ue := u.filter (·.lbi != lbi)

/-- Release the listed dedicated bearers, wherever they are. -/
def releaseDedicated (u : Ue) (es : List Nat) : Ue :=
  u.map fun c => { c with dedicated := c.dedicated.filter (!es.contains ·) }

/-- Whether `e` is a dedicated bearer. -/
def isDedicated (u : Ue) (e : Nat) : Bool := u.any (·.dedicated.contains e)

/-- Release what already uses identity `e`: the whole connection if it is its
default bearer, else the dedicated bearer. -/
@[req "REQ-29274-7.2.1-032" "REQ-29274-7.2.1-033" "REQ-29274-7.2.1-034"
  "REQ-29274-7.2.1-035"]
def releaseColliding (u : Ue) (e : Nat) : Ue :=
  releaseDedicated (releaseConnection u e) [e]

/-- Create Session: set up a PDN connection with default bearer `e`. -/
def createSession (u : Ue) (e : Nat) : Ue × Nat :=
  if validEbi e then (⟨e, []⟩ :: releaseColliding u e, CauseValue.requestAccepted)
  else (u, CauseValue.mandatoryIeIncorrect)

/-- Create Bearer: add dedicated bearer `e` to the connection named by the
Linked EPS Bearer ID. -/
@[req "REQ-29274-7.2.3-008"]
def createBearer (u : Ue) (lbi e : Nat) : Ue × Nat :=
  if !hasConnection u lbi then (u, CauseValue.contextNotFound)
  else if !validEbi e || (ebis u).contains e then (u, CauseValue.requestRejected)
  else
    (u.map fun c => if c.lbi = lbi then { c with dedicated := e :: c.dedicated } else c,
     CauseValue.requestAccepted)

/-- What a Delete Bearer Request names: the Linked EPS Bearer ID of a whole
connection, or dedicated bearers, never both. -/
inductive Deletion where
  | connection (lbi : Nat)
  | dedicated (ebis : List Nat)
  deriving DecidableEq, Repr

/-- Response to a Delete Bearer Request: the message cause and, for dedicated
bearers, the cause of each bearer context. -/
structure DeleteResult where
  cause : Nat
  bearers : List (Nat × Nat) := []
  deriving DecidableEq, Repr

/-- The cause of the message from those of its bearers. -/
def overallCause (cs : List (Nat × Nat)) : Nat :=
  if cs.all (·.2 == CauseValue.requestAccepted) then CauseValue.requestAccepted
  else if cs.any (·.2 == CauseValue.requestAccepted) then CauseValue.requestAcceptedPartially
  else CauseValue.contextNotFound

/-- Delete Bearer: the whole connection when the LBI is given, else the listed
dedicated bearers, each unknown one answered "Context Not Found". -/
@[req "REQ-29274-7.2.9.2-016" "REQ-29274-7.2.9.2-017" "REQ-29274-7.2.9.2-020"
  "REQ-29274-7.2.9.2-022"]
def deleteBearer (u : Ue) : Deletion → Ue × DeleteResult
  | .connection lbi =>
    if hasConnection u lbi then
      (releaseConnection u lbi, { cause := CauseValue.requestAccepted })
    else (u, { cause := CauseValue.contextNotFound })
  | .dedicated es =>
    let causes := es.map fun e =>
      (e, if isDedicated u e then CauseValue.requestAccepted else CauseValue.contextNotFound)
    (releaseDedicated u es, { cause := overallCause causes, bearers := causes })

/-- Delete Session: release the PDN connection of the Linked EPS Bearer ID. -/
def deleteSession (u : Ue) (lbi : Nat) : Ue × Nat :=
  if hasConnection u lbi then (releaseConnection u lbi, CauseValue.requestAccepted)
  else (u, CauseValue.contextNotFound)

/-- One request on the bearers of a UE. -/
inductive Request where
  | createSession (ebi : Nat)
  | createBearer (lbi ebi : Nat)
  | deleteBearer (d : Deletion)
  | deleteSession (lbi : Nat)
  deriving DecidableEq, Repr

/-- The connections after a request. -/
def step (u : Ue) : Request → Ue
  | .createSession e => (createSession u e).1
  | .createBearer l e => (createBearer u l e).1
  | .deleteBearer d => (deleteBearer u d).1
  | .deleteSession l => (deleteSession u l).1

/-! ## Invariants -/

private theorem ebis_releaseConnection (u : Ue) (l : Nat) :
    (ebis (releaseConnection u l)).Sublist (ebis u) := by
  induction u with
  | nil => simp [releaseConnection, ebis]
  | cons c u ih =>
    simp only [releaseConnection, List.filter_cons, ebis, List.flatMap_cons] at ih ⊢
    split
    · simp only [List.flatMap_cons]
      exact (List.Sublist.refl _).append ih
    · exact ih.trans (List.sublist_append_right _ _)

private theorem ebis_releaseDedicated (u : Ue) (es : List Nat) :
    (ebis (releaseDedicated u es)).Sublist (ebis u) := by
  induction u with
  | nil => simp [releaseDedicated, ebis]
  | cons c u ih =>
    simp only [releaseDedicated, List.map_cons, ebis, List.flatMap_cons] at ih ⊢
    exact (List.filter_sublist.cons_cons _).append ih

private theorem wf_sublist {u v : Ue} (h : Wf u) (s : (ebis v).Sublist (ebis u)) : Wf v :=
  ⟨h.1.sublist s, fun e he => h.2 e (s.subset he)⟩

/-- A released collision leaves identity `e` free, unless it named a
connection that was released as a whole. -/
private theorem not_mem_releaseColliding (u : Ue) (e : Nat) : e ∉ ebis (releaseColliding u e) := by
  simp only [ebis, releaseColliding, releaseDedicated, releaseConnection, List.mem_flatMap,
    List.mem_map, List.mem_filter, not_exists, not_and]
  rintro d ⟨c, ⟨-, hc⟩, rfl⟩ h
  simp only [PdnConnection.ebis, List.mem_cons, List.mem_filter] at h
  rcases h with h | ⟨-, h⟩
  · simp only [bne_iff_ne, ne_eq] at hc
    exact hc h.symm
  · simp at h

theorem createSession_wf (u : Ue) (e : Nat) (h : Wf u) : Wf (createSession u e).1 := by
  unfold createSession
  split
  · rename_i hv
    have s : (ebis (releaseColliding u e)).Sublist (ebis u) :=
      (ebis_releaseDedicated _ _).trans (ebis_releaseConnection _ _)
    have w := wf_sublist h s
    have cons : ebis (⟨e, []⟩ :: releaseColliding u e) = e :: ebis (releaseColliding u e) := by
      simp [ebis, PdnConnection.ebis]
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [cons, List.nodup_cons]
      exact ⟨not_mem_releaseColliding u e, w.1⟩
    · intro x hx
      dsimp only at hx
      rw [cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hv
      · exact w.2 x hx
  · exact h

private theorem ebis_add_perm (u : Ue) (l e : Nat) (hu : (u.map (·.lbi)).Nodup)
    (hl : hasConnection u l = true) :
    (ebis (u.map fun c => if c.lbi = l then { c with dedicated := e :: c.dedicated } else c)).Perm
      (e :: ebis u) := by
  induction u with
  | nil => simp [hasConnection] at hl
  | cons c u ih =>
    simp only [List.map_cons, List.nodup_cons] at hu
    by_cases hc : c.lbi = l
    · have rest : (u.map fun c =>
          if c.lbi = l then { c with dedicated := e :: c.dedicated } else c) = u := by
        have : ∀ d ∈ u, d.lbi ≠ l := fun d hd hdl =>
          hu.1 (List.mem_map.mpr ⟨d, hd, by rw [hdl, hc]⟩)
        conv => rhs; rw [← List.map_id u]
        exact List.map_congr_left fun d hd => by simp [this d hd]
      simp only [List.map_cons, hc, ite_true, rest, ebis, List.flatMap_cons, PdnConnection.ebis,
        List.cons_append]
      exact List.Perm.swap _ _ _
    · have hl' : hasConnection u l = true := by simpa [hasConnection, hc] using hl
      have := ih hu.2 hl'
      simp only [List.map_cons, hc, ite_false, ebis, List.flatMap_cons] at this ⊢
      exact (this.append_left _).trans List.perm_middle

private theorem lbis_nodup (u : Ue) (h : (ebis u).Nodup) : (u.map (·.lbi)).Nodup := by
  induction u with
  | nil => simp
  | cons c u ih =>
    simp only [ebis, List.flatMap_cons] at h
    obtain ⟨-, hu, hd⟩ := List.nodup_append.mp h
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih hu⟩
    obtain ⟨d, hd', hl⟩ := List.mem_map.mp hm
    exact hd c.lbi (by simp [PdnConnection.ebis]) c.lbi
      (List.mem_flatMap.mpr ⟨d, hd', by simp [PdnConnection.ebis, hl]⟩) rfl

theorem createBearer_wf (u : Ue) (l e : Nat) (h : Wf u) : Wf (createBearer u l e).1 := by
  unfold createBearer
  split
  · exact h
  · rename_i hc
    split
    · exact h
    · rename_i hv
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false,
        Bool.not_eq_true] at hv hc
      have perm := ebis_add_perm u l e (lbis_nodup u h.1) hc
      have free : e ∉ ebis u := by
        intro m
        have := List.contains_iff_mem.mpr m
        rw [hv.2] at this
        cases this
      refine ⟨perm.nodup_iff.mpr (List.nodup_cons.mpr ⟨free, h.1⟩), fun x hx => ?_⟩
      rcases List.mem_cons.mp (perm.mem_iff.mp hx) with rfl | hx
      · exact hv.1
      · exact h.2 x hx

theorem deleteBearer_wf (u : Ue) (d : Deletion) (h : Wf u) : Wf (deleteBearer u d).1 := by
  cases d with
  | connection l =>
    simp only [deleteBearer]
    split
    · exact wf_sublist h (ebis_releaseConnection _ _)
    · exact h
  | dedicated es => exact wf_sublist h (ebis_releaseDedicated _ _)

theorem deleteSession_wf (u : Ue) (l : Nat) (h : Wf u) : Wf (deleteSession u l).1 := by
  unfold deleteSession
  split
  · exact wf_sublist h (ebis_releaseConnection _ _)
  · exact h

/-- Every request keeps the identities unique and in range. -/
theorem step_wf (u : Ue) (r : Request) (h : Wf u) : Wf (step u r) := by
  cases r with
  | createSession e => exact createSession_wf u e h
  | createBearer l e => exact createBearer_wf u l e h
  | deleteBearer d => exact deleteBearer_wf u d h
  | deleteSession l => exact deleteSession_wf u l h

/-- Whatever the requests received, starting from no connection, the identities
stay unique and in range. -/
theorem run_wf (rs : List Request) : Wf (rs.foldl step []) := by
  have : ∀ u, Wf u → Wf (rs.foldl step u) := by
    induction rs with
    | nil => exact fun _ h => h
    | cons r rs ih => exact fun u h => ih _ (step_wf u r h)
  exact this [] ⟨by simp [ebis], by simp [ebis]⟩

/-- A UE never holds more than 15 bearers. -/
theorem at_most_fifteen_bearers (u : Ue) (h : Wf u) : (ebis u).length ≤ 15 := by
  have sub : ebis u ⊆ (List.range 15).map (· + 1) := by
    intro e he
    have := h.2 e he
    simp only [validEbi, Bool.and_eq_true, decide_eq_true_eq] at this
    exact List.mem_map.mpr ⟨e - 1, List.mem_range.mpr (by omega), by omega⟩
  simpa using (h.1.subperm sub).length_le

/-- Releasing a PDN connection frees all its identities: no dedicated bearer
outlives its default bearer. -/
theorem release_frees_all (u : Ue) (h : Wf u) (c : PdnConnection) (hc : c ∈ u) (e : Nat)
    (he : e ∈ c.ebis) : e ∉ ebis (releaseConnection u c.lbi) := by
  intro m
  obtain ⟨d, hd, hde⟩ := List.mem_flatMap.mp m
  obtain ⟨hdu, hne⟩ := List.mem_filter.mp hd
  have ne : d ≠ c := by
    rintro rfl
    simp at hne
  have pairwise := (List.nodup_flatMap.mp h.1).2
  have sym : Std.Symm (Function.onFun List.Disjoint PdnConnection.ebis) :=
    ⟨fun _ _ h _ hb ha => h ha hb⟩
  exact pairwise.forall hc hdu (Ne.symm ne) he hde

#guard (createBearer [⟨5, []⟩] 6 7).2 == CauseValue.contextNotFound
#guard (deleteBearer [⟨5, [6, 7]⟩] (.dedicated [6, 8])).2.cause ==
  CauseValue.requestAcceptedPartially
#guard (deleteBearer [⟨5, [6, 7]⟩] (.connection 5)).1 == []
#guard [Request.createSession 5, .createBearer 5 6, .createSession 6].foldl step [] ==
  [⟨6, []⟩, ⟨5, []⟩]

end FiveGLean.TS29274.Lifecycle
