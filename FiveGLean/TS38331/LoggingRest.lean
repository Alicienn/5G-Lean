/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clauses 5.5a to 5.5c: logged and application layer measurements

The contents of one logged entry, the handling of application layer reports in
idle and inactive, and the network-side data collection configuration.
-/

namespace FiveGLean.TS38331.LoggingRest

open FiveGLean.Spec

/-! ## One logged entry (5.5a.3.2) -/

structure Camping where
  anyCellSelection : Bool := false
  eventTriggered : Bool := false
  periodical : Bool := false
  lastSuitable : Nat := 0
  lastLogged : Nat := 0
  current : Nat := 0
  /-- The NSAG id of a failed slice-based reselection, and the cell
  reselected afterwards. -/
  nsagFailure : Option (Nat × Nat) := none
  deriving Repr, DecidableEq

structure LogEntry where
  relativeTime : Nat
  anyCellSelection : Bool := false
  servCell : Option Nat := none
  nsagId : Option Nat := none
  reselectedCell : Option Nat := none
  deriving Repr, DecidableEq

/-- The serving cell logged: the camped one, or, without a suitable cell, the
last suitable or last logged one. -/
@[req "REQ-38331-5.5.7.1-060" "REQ-38331-5.5.7.1-061" "REQ-38331-5.5.7.1-062"
  "REQ-38331-5.5.7.1-063"]
def servingCell (c : Camping) : Option Nat :=
  if !c.anyCellSelection then some c.current
  else if c.eventTriggered then some c.lastSuitable
  else if c.periodical then some c.lastLogged else none

@[req "REQ-38331-5.5.7.1-056" "REQ-38331-5.5.7.1-057" "REQ-38331-5.5.7.1-058"
  "REQ-38331-5.5.7.1-059"]
def logEntry (configuredAt now : Nat) (c : Camping) : LogEntry :=
  { relativeTime := now - configuredAt, anyCellSelection := c.anyCellSelection,
    servCell := servingCell c, nsagId := c.nsagFailure.map (·.1),
    reselectedCell := c.nsagFailure.map (·.2) }

@[req "REQ-38331-5.5.7.1-064" "REQ-38331-5.5.7.1-065"]
theorem camped_entry_logs_current_cell (t n : Nat) (c : Camping) (h : c.anyCellSelection = false) :
    (logEntry t n c).servCell = some c.current := by
  simp [logEntry, servingCell, h]

/-- After a failed slice-based reselection the NSAG and the cell reselected
afterwards are logged. -/
@[req "REQ-38331-5.5.7.1-066" "REQ-38331-5.5.7.1-067"]
theorem nsag_failure_logged (t n : Nat) (c : Camping) (i cell : Nat)
    (h : c.nsagFailure = some (i, cell)) :
    (logEntry t n c).nsagId = some i ∧ (logEntry t n c).reselectedCell = some cell := by
  simp [logEntry, h]

structure Frequencies where
  interFreqTarget : Option (List Nat) := none
  earlyMeas : Bool := false
  idleCarriers : List Nat := []
  sib4 : List Nat := []
  deriving Repr, DecidableEq

/-- The NR frequencies logged: those of SIB4, extended with the idle
measurement ones under early measurements, restricted to the targets when
given. -/
@[req "REQ-38331-5.5.7.1-068" "REQ-38331-5.5.7.1-069" "REQ-38331-5.5.7.1-070"
  "REQ-38331-5.5.7.1-071"]
def nrFrequencies (f : Frequencies) : List Nat :=
  let known := if f.earlyMeas then f.idleCarriers ++ f.sib4 else f.sib4
  f.interFreqTarget.elim known fun t => t.filter known.contains

@[req "REQ-38331-5.5.7.1-072" "REQ-38331-5.5.7.1-073"]
def interRatFrequencies (early : Bool) (idleEutra sib5 : List Nat) : List Nat :=
  if early then idleEutra ++ sib5 else sib5

theorem targets_restrict (f : Frequencies) (t : List Nat) (h : f.interFreqTarget = some t) :
    ∀ x ∈ nrFrequencies f, x ∈ t := by
  intro x hx
  simp only [nrFrequencies, h, Option.elim_some, List.mem_filter] at hx
  exact hx.1

/-! ## Application layer reports in idle and inactive (5.5b.1.2) -/

structure Report where
  priority : Option Nat := none
  received : Nat
  deriving Repr, DecidableEq

/-- Lowest priority goes first, then the oldest. -/
def before (a b : Report) : Bool :=
  a.priority.getD 0 < b.priority.getD 0 ||
    (a.priority.getD 0 == b.priority.getD 0 && a.received ≤ b.received)

@[req "REQ-38331-5.5.7.1-074" "REQ-38331-5.5.7.1-075"]
def discard (capacity : Nat) (reports : List Report) : List Report :=
  (reports.mergeSort before).drop (reports.length - capacity)

theorem memory_respected (c : Nat) (rs : List Report) : (discard c rs).length ≤ c := by
  simp only [discard, List.length_drop, List.length_mergeSort]
  omega

theorem nothing_discarded_with_room (c : Nat) (rs : List Report) (h : rs.length ≤ c) :
    (discard c rs).length = rs.length := by
  simp [discard, Nat.sub_eq_zero_of_le h]

/-- What upper layers are told about the area of the idle and inactive
configurations. -/
inductive Area where
  | inside
  | outside
  deriving Repr, DecidableEq

@[req "REQ-38331-5.5.7.1-076" "REQ-38331-5.5.7.1-077"]
def areaAtRelease (area : List Nat) (cell : Nat) : Area :=
  if area.contains cell then .inside else .outside

@[req "REQ-38331-5.5.7.1-078" "REQ-38331-5.5.7.1-079"]
def areaOnReselection (area : List Nat) (previous new : Nat) : Option Area :=
  if area.contains previous == area.contains new then none
  else some (areaAtRelease area new)

theorem no_indication_within_area (a : List Nat) (p n : Nat) (h : p ∈ a) (k : n ∈ a) :
    areaOnReselection a p n = none := by
  simp [areaOnReselection, h, k]

/-- The application layer measurement state of the UE. -/
structure AppLayer where
  /-- `VarAppLayerIdleConfig` entries, with their PLMN list. -/
  idleConfigs : List Nat := []
  unsentReports : List Nat := []
  reportingConfigured : Bool := false
  upperLayersInformed : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-38331-5.5.7.1-080" "REQ-38331-5.5.7.1-081" "REQ-38331-5.5.7.1-082"
  "REQ-38331-5.5.7.1-083"]
def reselectToEutra (a : AppLayer) : AppLayer :=
  { a with upperLayersInformed := true, idleConfigs := [], unsentReports := [],
           reportingConfigured := false }

theorem eutra_leaves_nothing_to_send (a : AppLayer) :
    (reselectToEutra a).unsentReports = [] ∧ (reselectToEutra a).reportingConfigured = false :=
  ⟨rfl, rfl⟩

/-! ## Network-side logged measurement configuration (5.5c.1.3) -/

structure CsiLogConfig where
  id : Nat
  content : Nat
  deriving Repr, DecidableEq

/-- The received configuration replaces the one with its identity, or is added,
and logging starts for it. -/
@[req "REQ-38331-5.5.7.1-084" "REQ-38331-5.5.7.1-085"]
def addOrModify (configs : List CsiLogConfig) (c : CsiLogConfig) : List CsiLogConfig × Nat :=
  (if configs.any (·.id == c.id) then configs.map fun x => if x.id == c.id then c else x
    else configs ++ [c], c.id)

theorem added_is_present (cs : List CsiLogConfig) (c : CsiLogConfig) :
    c ∈ (addOrModify cs c).1 := by
  unfold addOrModify
  dsimp only
  split
  · rename_i h
    obtain ⟨x, hx, e⟩ := List.any_eq_true.mp h
    refine List.mem_map.mpr ⟨x, hx, ?_⟩
    simp only [e, ite_true]
  · simp

/-! ## Examples -/

#guard nrFrequencies { interFreqTarget := some [1, 2], sib4 := [2, 3] } = [2]
#guard (discard 1 [⟨some 2, 0⟩, ⟨some 1, 5⟩]) = [⟨some 2, 0⟩]
#guard areaOnReselection [1] 1 2 = some .outside

end FiveGLean.TS38331.LoggingRest
