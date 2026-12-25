/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clauses 5.8.6.2 and 5.8.6.2a: choosing the synchronisation source

Which source a sidelink UE takes on its frequencies, with or without
`sl-SyncFreqList`, and the priority groups of the candidate reference UEs, GNSS
and cells.
-/

namespace FiveGLean.TS38331.SyncRefSelect

open FiveGLean.Spec

inductive Priority where
  | gnbEnb
  | gnss
  deriving Repr, DecidableEq

structure Freq where
  id : Nat
  /-- Configured by dedicated signalling or SIB12. -/
  networkConfigured : Bool := false
  /-- Only in the preconfiguration. -/
  preconfigured : Bool := false
  priority : Option Priority := none
  deriving Repr, DecidableEq

inductive Choice where
  | cell (frequency : Nat)
  | gnss (frequency : Nat)
  | search (frequencies : List Nat)
  deriving Repr, DecidableEq

/-- GNSS applies when the network does not ask for gNB or eNB timing, or the
preconfiguration asks for GNSS, and GNSS is reliable. -/
def wantsGnss (f : Freq) (gnssReliable : Bool) : Bool :=
  gnssReliable &&
    ((f.networkConfigured && f.priority != some .gnbEnb) ||
      (f.preconfigured && f.priority == some .gnss))

/-- One frequency without a `sl-SyncFreqList`. -/
def single (f : Freq) (gnssReliable : Bool) : Choice :=
  if f.networkConfigured && f.priority == some .gnbEnb then .cell f.id
  else if wantsGnss f gnssReliable then .gnss f.id else .search [f.id]

/-- With a `sl-SyncFreqList` that names at least one concerned frequency, one of
the concerned frequencies it names is the synchronisation carrier. `none`
otherwise: the rules without a list apply. -/
@[req "REQ-38331-5.8.6.2-006" "REQ-38331-5.8.6.2-007" "REQ-38331-5.8.6.2-008"
  "REQ-38331-5.8.6.2-009"]
def fromList (concerned : List Freq) (slSyncFreqList : List Nat) (gnssReliable : Bool) :
    Option Choice :=
  let listed := concerned.filter fun f => slSyncFreqList.contains f.id
  if listed.isEmpty then none
  else
    match listed.find? fun f => f.networkConfigured && f.priority == some .gnbEnb with
    | some f => some (.cell f.id)
    | none =>
      match listed.find? (wantsGnss · gnssReliable) with
      | some f => some (.gnss f.id)
      | none => some (.search (listed.map (·.id)))

#guard fromList [⟨1, true, false, none⟩, ⟨2, true, false, some .gnbEnb⟩] [2] false =
  some (.cell 2)
#guard fromList [⟨1, true, false, some .gnbEnb⟩, ⟨2, true, false, none⟩] [2] false =
  some (.search [2])
#guard fromList [⟨1, true, false, none⟩] [7] true = none

theorem unreliable_gnss_not_chosen (f : Freq) (n : Nat) : single f false ≠ .gnss n := by
  unfold single wantsGnss
  split <;> simp

/-! ## Priority groups -/

inductive Source where
  /-- A reference UE with its SLSSID and in-coverage bit. -/
  | ue (slssid : Nat) (inCoverage : Bool) (onAllocation3 : Bool)
  | gnss
  | cell
  deriving Repr, DecidableEq

inductive Mode where
  | gnbEnb
  /-- GNSS priority, with `sl-NbAsSync`. -/
  | gnss (nbAsSync : Bool)
  deriving Repr, DecidableEq

/-- SLSSIDs 1 to 335 are those of in-coverage reference UEs. -/
def inCoverageSet (slssid : Nat) : Bool := 1 ≤ slssid && slssid ≤ 335

def gnssDirect (slssid : Nat) (inCoverage onAllocation3 : Bool) : Bool :=
  slssid == 0 && (inCoverage || onAllocation3)

def gnssIndirect (slssid : Nat) (inCoverage onAllocation3 : Bool) : Bool :=
  (slssid == 0 && !inCoverage && !onAllocation3) || (slssid == 337 && !inCoverage)

/-- Group under gNB or eNB priority. A source that a list does not name ranks
7, after every listed one. -/
def networkGroup : Source → Nat
  | .ue s cov alloc =>
    if inCoverageSet s then (if cov then 1 else 2)
    else if gnssDirect s cov alloc then 4
    else if gnssIndirect s cov alloc then 5 else 6
  | .gnss => 3
  | .cell => 7

/-- Group under GNSS priority with cells usable as sources. -/
def gnssGroup : Source → Nat
  | .ue s cov alloc =>
    if gnssDirect s cov alloc then 1
    else if gnssIndirect s cov alloc then 2
    else if inCoverageSet s then (if cov then 4 else 5) else 6
  | .gnss => 7
  | .cell => 3

/-- Group under GNSS priority without cells. -/
def gnssOnlyGroup : Source → Nat
  | .ue s cov alloc =>
    if gnssDirect s cov alloc then 1 else if gnssIndirect s cov alloc then 2 else 3
  | .gnss => 7
  | .cell => 7

def group : Mode → Source → Nat
  | .gnbEnb, s => networkGroup s
  | .gnss true, s => gnssGroup s
  | .gnss false, s => gnssOnlyGroup s

structure Candidate where
  source : Source
  /-- PSBCH-RSRP or S-RSRP. -/
  level : Int
  deriving Repr, DecidableEq

/-- Lower group first, then stronger signal. -/
def better (m : Mode) (a b : Candidate) : Bool :=
  group m a.source < group m b.source ||
    (group m a.source == group m b.source && b.level ≤ a.level)

/-- The source of the best priority group, then the strongest. -/
def select (m : Mode) (candidates : List Candidate) : Option Candidate :=
  candidates.foldl (fun best c =>
    match best with
    | none => some c
    | some b => if better m c b then some c else some b) none

private theorem fold_some (m : Mode) (l : List Candidate) (b : Candidate) :
    ∃ x, l.foldl (fun best c =>
      match best with
      | none => some c
      | some b => if better m c b then some c else some b) (some b) = some x ∧
      (x = b ∨ x ∈ l) := by
  induction l generalizing b with
  | nil => exact ⟨b, rfl, .inl rfl⟩
  | cons c cs ih =>
    simp only [List.foldl_cons]
    split
    · obtain ⟨x, e, h⟩ := ih c
      refine ⟨x, e, .inr ?_⟩
      cases h with
      | inl h => exact h ▸ List.mem_cons_self
      | inr h => exact List.mem_cons_of_mem _ h
    · obtain ⟨x, e, h⟩ := ih b
      exact ⟨x, e, h.imp_right (List.mem_cons_of_mem _)⟩

theorem selected_is_candidate (m : Mode) (l : List Candidate) (x : Candidate)
    (h : select m l = some x) : x ∈ l := by
  cases l with
  | nil => simp [select] at h
  | cons c cs =>
    obtain ⟨y, e, k⟩ := fold_some m cs c
    have : y = x := by
      have : select m (c :: cs) = some y := e
      rw [this] at h
      exact Option.some.inj h
    subst this
    cases k with
    | inl k => exact k ▸ List.mem_cons_self
    | inr k => exact List.mem_cons_of_mem _ k

/-! ## Selection after the search -/

/-- What a UE detects on one frequency. -/
structure Detection where
  /-- PSBCH-RSRP minimum requirement of TS 38.133. -/
  minimum : Int
  /-- `sl-SyncRefMinHyst`. -/
  minHyst : Int
  /-- Reference UEs, each with whether its `MasterInformationBlockSidelink` was
  received. -/
  ues : List (Candidate × Bool)
  /-- Level of a GNSS that is detected and reliable. -/
  reliableGnss : Option Int := none
  /-- Level of a detected cell. -/
  cell : Option Int := none

/-- The candidate SyncRef UEs (above the minimum by the hysteresis, MIB
received), a reliable GNSS and a detected cell. -/
def Detection.candidates (d : Detection) : List Candidate :=
  (d.ues.filter fun u => d.minimum + d.minHyst < u.1.level && u.2).map (·.1) ++
    (d.reliableGnss.map (⟨.gnss, ·⟩)).toList ++ (d.cell.map (⟨.cell, ·⟩)).toList

/-- After the search on the listed frequencies, a UE that has selected no
reference takes, on each of them where it detects something, the source of the
best priority group. -/
@[req "REQ-38331-5.8.6.2-010"]
def selectAfterSearch (m : Mode) (choice : Option Choice) (alreadySelected : Bool)
    (detected : Nat → Detection) : List (Nat × Candidate) :=
  match choice, alreadySelected with
  | some (.search frequencies), false =>
    frequencies.filterMap fun f => (select m (detected f).candidates).map (f, ·)
  | _, _ => []

#guard selectAfterSearch .gnbEnb (some (.search [4])) false
    (fun _ => ⟨-110, 3, [(⟨.ue 5 true false, -100⟩, false), (⟨.ue 0 true false, -108⟩, true),
      (⟨.ue 7 true false, -105⟩, true)], some 0, none⟩) =
  [(4, ⟨.ue 7 true false, -105⟩)]

/-! ## Place in the priority order (5.8.6.2a) -/

/-- In mode `m`, `s` belongs to priority group `g`, and of two sources of that
group the one with the higher PSBCH-RSRP is preferred. -/
def Ranked (m : Mode) (s : Source) (g : Nat) : Prop :=
  group m s = g ∧ ∀ (other : Source) (level otherLevel : Int), group m other = g →
    better m ⟨s, level⟩ ⟨other, otherLevel⟩ = decide (otherLevel ≤ level)

theorem ranked (m : Mode) (s : Source) (g : Nat) (h : group m s = g) : Ranked m s g := by
  refine ⟨h, fun other level otherLevel k => ?_⟩
  simp [better, h, k]

/-- gNB or eNB priority: the reference UEs of the in-coverage set. -/
@[req "REQ-38331-5.8.6.2-011" "REQ-38331-5.8.6.2-012"]
theorem ranked_in_coverage_network (s : Nat) (h : inCoverageSet s = true) (alloc : Bool) :
    Ranked .gnbEnb (.ue s true alloc) 1 ∧ Ranked .gnbEnb (.ue s false alloc) 2 :=
  ⟨ranked _ _ _ (by simp [group, networkGroup, h]),
    ranked _ _ _ (by simp [group, networkGroup, h])⟩

/-- gNB or eNB priority: the reference UEs timed by GNSS, directly or not. -/
@[req "REQ-38331-5.8.6.2-014" "REQ-38331-5.8.6.2-015" "REQ-38331-5.8.6.2-016"]
theorem ranked_gnss_timed_network (alloc cov : Bool) :
    Ranked .gnbEnb (.ue 0 true alloc) 4 ∧ Ranked .gnbEnb (.ue 0 cov true) 4 ∧
    Ranked .gnbEnb (.ue 0 false false) 5 ∧ Ranked .gnbEnb (.ue 337 false alloc) 5 :=
  ⟨ranked _ _ _ rfl, ranked _ _ _ (by cases cov <;> rfl), ranked _ _ _ rfl, ranked _ _ _ rfl⟩

/-- GNSS priority with `sl-NbAsSync`: the GNSS-timed reference UEs, then the
cells. -/
@[req "REQ-38331-5.8.6.2-018" "REQ-38331-5.8.6.2-019" "REQ-38331-5.8.6.2-020"
  "REQ-38331-5.8.6.2-021"]
theorem ranked_gnss_priority_with_cells (alloc cov : Bool) :
    Ranked (.gnss true) (.ue 0 true alloc) 1 ∧ Ranked (.gnss true) (.ue 0 cov true) 1 ∧
    Ranked (.gnss true) (.ue 0 false false) 2 ∧ Ranked (.gnss true) (.ue 337 false alloc) 2 ∧
    group (.gnss true) .cell = 3 :=
  ⟨ranked _ _ _ rfl, ranked _ _ _ (by cases cov <;> rfl), ranked _ _ _ rfl, ranked _ _ _ rfl,
    rfl⟩

/-- GNSS priority with `sl-NbAsSync`: the reference UEs of the in-coverage set
come after the cells. -/
@[req "REQ-38331-5.8.6.2-022" "REQ-38331-5.8.6.2-023"]
theorem ranked_in_coverage_gnss (s : Nat) (h : inCoverageSet s = true) (alloc : Bool) :
    Ranked (.gnss true) (.ue s true alloc) 4 ∧ Ranked (.gnss true) (.ue s false alloc) 5 := by
  have a : s ≠ 0 := by
    intro e
    simp [e, inCoverageSet] at h
  have b : s ≠ 337 := by
    intro e
    simp [e, inCoverageSet] at h
  exact ⟨ranked _ _ _ (by simp [group, gnssGroup, gnssDirect, gnssIndirect, h, a]),
    ranked _ _ _ (by simp [group, gnssGroup, gnssDirect, gnssIndirect, h, a, b])⟩

/-- GNSS priority without `sl-NbAsSync`: the GNSS-timed reference UEs, then every
other reference UE. -/
@[req "REQ-38331-5.8.6.2-025" "REQ-38331-5.8.6.2-026" "REQ-38331-5.8.6.2-027"
  "REQ-38331-5.8.6.2-028"]
theorem ranked_gnss_priority_without_cells (alloc cov : Bool) :
    Ranked (.gnss false) (.ue 0 true alloc) 1 ∧ Ranked (.gnss false) (.ue 0 cov true) 1 ∧
    Ranked (.gnss false) (.ue 0 false false) 2 ∧ Ranked (.gnss false) (.ue 337 false alloc) 2 ∧
    ∀ s c, s ≠ 0 → (s = 337 → c = true) → Ranked (.gnss false) (.ue s c alloc) 3 := by
  refine ⟨ranked _ _ _ rfl, ranked _ _ _ (by cases cov <;> rfl), ranked _ _ _ rfl,
    ranked _ _ _ rfl, fun s c a b => ranked _ _ _ ?_⟩
  by_cases e : s = 337
  · simp [group, gnssOnlyGroup, gnssDirect, gnssIndirect, e, b e]
  · simp [group, gnssOnlyGroup, gnssDirect, gnssIndirect, a, e]

/-! ## Examples -/

#guard networkGroup (.ue 5 true false) = 1
#guard gnssGroup .cell = 3
#guard select .gnbEnb [⟨.gnss, 0⟩, ⟨.ue 5 false false, -90⟩] =
  some ⟨.ue 5 false false, -90⟩

end FiveGLean.TS38331.SyncRefSelect
