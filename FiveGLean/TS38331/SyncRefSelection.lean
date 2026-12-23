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
@[req "REQ-38331-5.8.6.2-003" "REQ-38331-5.8.6.2-004" "REQ-38331-5.8.6.2-005"]
def single (f : Freq) (gnssReliable : Bool) : Choice :=
  if f.networkConfigured && f.priority == some .gnbEnb then .cell f.id
  else if wantsGnss f gnssReliable then .gnss f.id else .search [f.id]

/-- With a list, one of its frequencies is taken as the synchronisation
carrier. -/
@[req "REQ-38331-5.8.6.2-006" "REQ-38331-5.8.6.2-007" "REQ-38331-5.8.6.2-008"
  "REQ-38331-5.8.6.2-009"]
def fromList (frequencies : List Freq) (gnssReliable : Bool) : Choice :=
  match frequencies.find? fun f => f.networkConfigured && f.priority == some .gnbEnb with
  | some f => .cell f.id
  | none =>
    match frequencies.find? (wantsGnss · gnssReliable) with
    | some f => .gnss f.id
    | none => .search (frequencies.map (·.id))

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
@[req "REQ-38331-5.8.6.2-011" "REQ-38331-5.8.6.2-012" "REQ-38331-5.8.6.2-013"
  "REQ-38331-5.8.6.2-014"]
def networkGroup : Source → Nat
  | .ue s cov alloc =>
    if inCoverageSet s then (if cov then 1 else 2)
    else if gnssDirect s cov alloc then 4
    else if gnssIndirect s cov alloc then 5 else 6
  | .gnss => 3
  | .cell => 7

/-- Under gNB or eNB priority, UEs timed indirectly by GNSS come after those
timed by it, and all other UEs last. -/
@[req "REQ-38331-5.8.6.2-015" "REQ-38331-5.8.6.2-016" "REQ-38331-5.8.6.2-017"]
theorem network_lower_groups (alloc : Bool) :
    networkGroup (.ue 0 false false) = 5 ∧ networkGroup (.ue 337 false alloc) = 5 ∧
      ∀ s cov, inCoverageSet s = false → s ≠ 0 → s ≠ 337 →
        networkGroup (.ue s cov alloc) = 6 := by
  refine ⟨rfl, rfl, fun s cov h a b => ?_⟩
  simp [networkGroup, gnssDirect, gnssIndirect, h, a, b]

/-- Group under GNSS priority with cells usable as sources. -/
@[req "REQ-38331-5.8.6.2-018" "REQ-38331-5.8.6.2-019" "REQ-38331-5.8.6.2-020"
  "REQ-38331-5.8.6.2-021"]
def gnssGroup : Source → Nat
  | .ue s cov alloc =>
    if gnssDirect s cov alloc then 1
    else if gnssIndirect s cov alloc then 2
    else if inCoverageSet s then (if cov then 4 else 5) else 6
  | .gnss => 7
  | .cell => 3

/-- Under GNSS priority, in-coverage reference UEs come after the cells. -/
@[req "REQ-38331-5.8.6.2-022" "REQ-38331-5.8.6.2-023" "REQ-38331-5.8.6.2-024"]
theorem gnss_lower_groups (alloc : Bool) :
    (∀ s, inCoverageSet s = true →
      gnssGroup (.ue s true alloc) = 4 ∧ gnssGroup (.ue s false alloc) = 5) ∧
    ∀ s cov, inCoverageSet s = false → s ≠ 0 → s ≠ 337 → gnssGroup (.ue s cov alloc) = 6 := by
  refine ⟨fun s h => ?_, fun s cov h a b => ?_⟩
  · have a : s ≠ 0 := by
      intro e
      simp [e, inCoverageSet] at h
    have b : s ≠ 337 := by
      intro e
      simp [e, inCoverageSet] at h
    simp [gnssGroup, gnssDirect, gnssIndirect, h, a, b]
  · simp [gnssGroup, gnssDirect, gnssIndirect, h, a, b]

/-- Group under GNSS priority without cells. -/
@[req "REQ-38331-5.8.6.2-025" "REQ-38331-5.8.6.2-026" "REQ-38331-5.8.6.2-027"
  "REQ-38331-5.8.6.2-028"]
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
@[req "REQ-38331-5.8.6.2-010"]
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

/-! ## Examples -/

#guard networkGroup (.ue 5 true false) = 1
#guard gnssGroup .cell = 3
#guard select .gnbEnb [⟨.gnss, 0⟩, ⟨.ue 5 false false, -90⟩] =
  some ⟨.ue 5 false false, -90⟩

end FiveGLean.TS38331.SyncRefSelect
