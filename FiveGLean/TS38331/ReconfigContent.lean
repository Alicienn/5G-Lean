/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.3.5.3: reporting state

The reporting fields that a reconfiguration configures. The reception procedure,
which executes the parts of the message, is in `Reception`; what follows it is in
`Completion`.
-/

namespace FiveGLean.TS38331.ReconfigContent

open FiveGLean.Spec

/-- `setup` or `release` of a `SetupRelease` field. -/
inductive Sr where
  | setup
  | release
  deriving Repr, DecidableEq

/-- A procedure that the reception procedure hands over to. -/
inductive Act where
  | perform (clause : String)
  deriving Repr, DecidableEq

def when_ (c : Bool) (l : List Act) : List Act := if c then l else []

/-! ## Gap reporting and on demand SIB requests -/

/-- Which information the UE is configured to report or request. -/
structure Reporting where
  needForGaps : Bool := false
  needForNcsgNr : Bool := false
  needForNcsgEutra : Bool := false
  onDemandSib : Bool := false
  t350Running : Bool := false
  deriving Repr, DecidableEq

/-- A `setup` configures the reporting, a `release` removes it, and absence
leaves it. -/
def applySr (field : Option Sr) (old : Bool) : Bool :=
  match field with
  | some .setup => true
  | some .release => false
  | none => old

@[req "REQ-38331-5.3.5.3-036" "REQ-38331-5.3.5.3-037" "REQ-38331-5.3.5.3-038"
  "REQ-38331-5.3.5.3-039"]
def updateNrGapReporting (gaps ncsg : Option Sr) (r : Reporting) : Reporting :=
  { r with needForGaps := applySr gaps r.needForGaps, needForNcsgNr := applySr ncsg r.needForNcsgNr }

@[req "REQ-38331-5.3.5.3-040" "REQ-38331-5.3.5.3-041"]
def updateEutraGapReporting (ncsg : Option Sr) (r : Reporting) : Reporting :=
  { r with needForNcsgEutra := applySr ncsg r.needForNcsgEutra }

/-- Releasing the on demand SIB request also stops T350. -/
@[req "REQ-38331-5.3.5.3-042" "REQ-38331-5.3.5.3-043" "REQ-38331-5.3.5.3-044"]
def updateOnDemandSib (field : Option Sr) (r : Reporting) : Reporting :=
  { r with onDemandSib := applySr field r.onDemandSib,
           t350Running := r.t350Running && field != some .release }

theorem release_stops_t350 (r : Reporting) :
    (updateOnDemandSib (some .release) r).t350Running = false ∧
      (updateOnDemandSib (some .release) r).onDemandSib = false := by
  simp [updateOnDemandSib, applySr]

/-! ## Application layer measurements -/

structure AppConfig where
  id : Nat
  idleInactive : Bool
  plmns : List Nat
  deriving Repr, DecidableEq

structure AppState where
  configs : List AppConfig := []
  /-- Reports not yet fully given to lower layers. -/
  pending : List (Nat × Nat) := []
  released : List Nat := []
  deriving Repr, DecidableEq

/-- Release the idle/inactive configurations that satisfy `drop`: upper layers
are told, variables and pending reports go. -/
def releaseApp (drop : AppConfig → Bool) (s : AppState) : AppState :=
  let gone := (s.configs.filter fun c => c.idleInactive && drop c).map (·.id)
  { configs := s.configs.filter fun c => !(c.idleInactive && drop c),
    pending := s.pending.filter fun p => !gone.contains p.1,
    released := s.released ++ gone }

/-- A configuration whose PLMN list lacks the registered PLMN is released. -/
@[req "REQ-38331-5.3.5.3-052" "REQ-38331-5.3.5.3-053" "REQ-38331-5.3.5.3-054"
  "REQ-38331-5.3.5.3-055"]
def releaseOutsidePlmn (rplmn : Nat) (s : AppState) : AppState :=
  releaseApp (fun c => !c.plmns.contains rplmn) s

/-- Without `idleInactiveReportAllowed`, the idle/inactive ones are all
released. -/
@[req "REQ-38331-5.3.5.3-057" "REQ-38331-5.3.5.3-058" "REQ-38331-5.3.5.3-059"
  "REQ-38331-5.3.5.3-060"]
def releaseNotAllowed (allowed : Bool) (s : AppState) : AppState :=
  if allowed then s else releaseApp (fun _ => true) s

theorem released_reports_discarded (drop : AppConfig → Bool) (s : AppState) (i : Nat)
    (c : AppConfig) (h : c ∈ s.configs) (hd : c.idleInactive && drop c = true) (hi : c.id = i) :
    ∀ p ∈ (releaseApp drop s).pending, p.1 ≠ i := by
  intro p hp hpi
  have := (List.mem_filter.mp hp).2
  have mem : i ∈ (s.configs.filter fun c => c.idleInactive && drop c).map (·.id) :=
    List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨h, hd⟩, hi⟩
  rw [hpi] at this
  simp [mem] at this

/-- With permission, the idle reporting runs after the completion message;
the configuration procedure then applies. -/
@[req "REQ-38331-5.3.5.3-056" "REQ-38331-5.3.5.3-061"]
def appLayerFollowUp (allowed hasIdleConfig : Bool) : List Act :=
  when_ (allowed && hasIdleConfig) [.perform "5.7.16.2 after completion"]
    ++ [.perform "5.3.5.13d"]

end FiveGLean.TS38331.ReconfigContent
