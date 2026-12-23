/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36423.Global.Setup

/-!
# eNB Configuration Update (TS 36.423 clause 8.3.5)

An eNB sends the cells that it added, modified or deleted, changes to its GU Group IDs, and
coverage modifications.
-/

namespace FiveGLean.TS36423.Global

open FiveGLean.TS36423.EnDc (Initiator SetupFailure Cause)

/-- A `Coverage Modification List` item. -/
structure CoverageModification where
  cell : Nat
  coverageState : Nat
  /-- `Cell Deployment Status Indicator`: the change is planned, not yet in use. -/
  planned : Bool := false
  /-- `Cell Replacing Info`. -/
  replacing : List Nat := []
  deriving DecidableEq, Repr

/-- `ENB CONFIGURATION UPDATE`. -/
structure EnbConfigUpdate where
  add : List EnbCell := []
  /-- Modified cells, identified by their old ECGI. -/
  modify : List (Nat × EnbCell) := []
  delete : List Nat := []
  guGroupAdd : List Nat := []
  guGroupDelete : List Nat := []
  coverage : List CoverageModification := []
  deriving DecidableEq, Repr

/-- The information a node holds about a peer's cells. -/
structure EnbPeer where
  config : EnbConfig := {}
  /-- Planned coverage configurations, one per cell. -/
  planned : List (Nat × Nat) := []
  /-- Activated coverage configurations. -/
  active : List (Nat × Nat) := []
  deriving DecidableEq, Repr

/-- The entry that updates a cell: the whole record, with the whole neighbour and MBMS service
area lists. -/
@[req "REQ-36423-8.3.5.2-010" "REQ-36423-8.3.5.2-014" "REQ-36423-8.3.5.2-001"]
def enbModifyEntry (current : EnbCell) : Nat × EnbCell := (current.ecgi, current)

/-- A modified cell takes the new record, which overwrites its information and neighbour
list. -/
@[req "REQ-36423-8.3.5.2-006" "REQ-36423-8.3.5.2-011"]
def modifyEnbCell (modify : List (Nat × EnbCell)) (c : EnbCell) : EnbCell :=
  match modify.find? (·.1 == c.ecgi) with
  | some (_, n) => n
  | none => c

/-- The served cells after an update: deleted, modified, then added. -/
@[req "REQ-36423-8.3.5.2-002" "REQ-36423-8.3.5.2-003" "REQ-36423-8.3.5.2-012"]
def applyEnbCells (u : EnbConfigUpdate) (cells : List EnbCell) : List EnbCell :=
  (cells.filter (fun c => !u.delete.contains c.ecgi)).map (modifyEnbCell u.modify) ++ u.add

/-- The GU Group ID list after an update. -/
@[req "REQ-36423-8.3.5.2-016" "REQ-36423-8.3.5.2-017"]
def applyGuGroups (u : EnbConfigUpdate) (l : List Nat) : List Nat :=
  let kept := l.filter (fun g => !u.guGroupDelete.contains g)
  kept ++ u.guGroupAdd.filter (fun g => !kept.contains g)

/-- Every GU Group ID to be added is in the list afterwards, also one that the same update
deletes. -/
theorem applyGuGroups_added (u : EnbConfigUpdate) (l : List Nat) (g : Nat)
    (h : g ∈ u.guGroupAdd) : g ∈ applyGuGroups u l := by
  unfold applyGuGroups
  by_cases hl : g ∈ l <;> by_cases hd : g ∈ u.guGroupDelete <;> simp_all

theorem applyGuGroups_deleted (u : EnbConfigUpdate) (l : List Nat) (g : Nat)
    (h : g ∈ u.guGroupDelete) (ha : g ∉ u.guGroupAdd) : g ∉ applyGuGroups u l := by
  simp [applyGuGroups, List.mem_filter, h, ha]

/-- Coverage modifications: a planned one replaces the planned configuration of the cell, one
without the indicator is activated and replaces any previous configuration. -/
@[req "REQ-36423-8.3.5.2-031" "REQ-36423-8.3.5.2-032" "REQ-36423-8.3.5.2-034"]
def applyCoverage (p : EnbPeer) (m : CoverageModification) : EnbPeer :=
  let others (l : List (Nat × Nat)) := l.filter (·.1 != m.cell)
  if m.planned then { p with planned := others p.planned ++ [(m.cell, m.coverageState)] }
  else { p with planned := others p.planned, active := others p.active ++
    [(m.cell, m.coverageState)] }

/-- The cells that may replace a cell being reconfigured, as handover targets. -/
@[req "REQ-36423-8.3.5.2-033"]
def alternativeTargets (m : CoverageModification) : List Nat :=
  if m.planned then m.replacing else []

/-- The data about a peer after an accepted update. An update without any IE changes
nothing. -/
def applyEnbUpdate (u : EnbConfigUpdate) (p : EnbPeer) : EnbPeer :=
  u.coverage.foldl applyCoverage
    { p with config :=
      { cells := applyEnbCells u p.config.cells
        guGroupIds := applyGuGroups u p.config.guGroupIds } }

/-- An update without any IE leaves the configuration as it was. -/
@[req "REQ-36423-8.3.5.2-027"]
theorem applyEnbUpdate_empty (p : EnbPeer) : applyEnbUpdate {} p = p := by
  have hm : modifyEnbCell [] = id := by funext c; rfl
  have hc : applyEnbCells {} p.config.cells = p.config.cells := by
    simp [applyEnbCells, hm, List.filter_eq_self]
  have hg : applyGuGroups {} p.config.guGroupIds = p.config.guGroupIds := by
    simp [applyGuGroups, List.filter_eq_self]
  unfold applyEnbUpdate
  rw [hc, hg]
  rfl

/-- The answer of the peer: acknowledge and apply, or fail and keep the old data. -/
@[req "REQ-36423-8.3.5.2-026" "REQ-36423-8.3.5.3-001" "REQ-36423-8.3.5.3-003"]
def respondEnbUpdate (accepts : Bool) (cause : Cause) (timeToWait : Option Nat)
    (u : EnbConfigUpdate) (p : EnbPeer) : EnbPeer × Except SetupFailure Unit :=
  if accepts then (applyEnbUpdate u p, .ok ())
  else (p, .error { cause := cause, timeToWait := timeToWait })

theorem respondEnbUpdate_failure (c : Cause) (w : Option Nat) (u : EnbConfigUpdate)
    (p : EnbPeer) : (respondEnbUpdate false c w u p).1 = p := rfl

/-- A further update starts only after the previous one completed, and only the identical one
may be repeated while unanswered. -/
@[req "REQ-36423-8.3.5.2-028" "REQ-36423-8.3.5.4-001"]
theorem enbUpdate_identical (s : Initiator EnbConfigUpdate) (now size : Nat)
    (p req : EnbConfigUpdate) (h : s.outstanding = some p)
    (hm : s.mayInitiate now req size = true) : req = p :=
  Initiator.identical s now size p req h hm

/-- After a failure with a Time To Wait, the eNB waits before trying again. -/
@[req "REQ-36423-8.3.5.3-002"]
theorem enbUpdate_waits (s : Initiator EnbConfigUpdate) (now later w size : Nat)
    (req : EnbConfigUpdate) (f : SetupFailure) (hw : f.timeToWait = some w) (hl : later < now + w) :
    (s.failed now f).mayInitiate later req size = false :=
  Initiator.waits s now later size w f req hw hl

/-- A node that signalled its frequency band indicator priority but did not receive the peer's
one answers a late priority with its own configuration update. -/
@[req "REQ-36423-8.3.5.2-035"]
def mustSignalPriority (storedPeerPriority signalledOwn receivedNow : Bool) : Bool :=
  !storedPeerPriority && signalledOwn && receivedNow

/-- What the peer may use of an added or modified cell, the multiband information when
supported. -/
@[req "REQ-36423-8.3.5.2-004" "REQ-36423-8.3.5.2-005" "REQ-36423-8.3.5.2-007"
  "REQ-36423-8.3.5.2-009"]
def updatedCellUse (supported : Bool) (u : EnbConfigUpdate) : List CellUse :=
  (u.add ++ u.modify.map (·.2)).map (useCell supported)

/-- The remaining information of the cells that the peer may use. -/
@[req "REQ-36423-8.3.5.2-013" "REQ-36423-8.3.5.2-015" "REQ-36423-8.3.5.2-029"
  "REQ-36423-8.3.5.2-030"]
theorem updatedCellUse_added (u : EnbConfigUpdate) (c : EnbCell) (h : c ∈ u.add) :
    useCell true c ∈ updatedCellUse true u :=
  List.mem_map_of_mem (List.mem_append_left _ h)

/-- The neighbour cells that the peer may use to update its neighbour relations. -/
@[req "REQ-36423-8.3.5.2-018" "REQ-36423-8.3.5.2-023" "REQ-36423-8.3.5.2-021"
  "REQ-36423-8.3.5.2-022"]
def updatedNeighbourRelations (u : EnbConfigUpdate) : List (Nat × Option Nat) :=
  (u.add ++ u.modify.map (·.2)).flatMap (fun c => c.neighbours ++ c.nrNeighbours)

/-- A subframe that the sender designates almost blank: one of its ABS pattern. -/
def designatedAbs (abs : List Nat) (subframe : Nat) : Bool := abs.contains subframe

/-- An MBSFN subframe that coincides with an ABS is designated as ABS. -/
@[req "REQ-36423-8.3.5.2-008"]
theorem designatedAbs_mbsfn (mbsfn abs : List Nat) (s : Nat) (_h : s ∈ mbsfn) (ha : s ∈ abs) :
    designatedAbs abs s = true := by
  simpa [designatedAbs] using ha

/-- The NR neighbour cells of the updated cells, which the peer may use. -/
@[req "REQ-36423-8.3.5.2-025"]
def updatedNrNeighbours (u : EnbConfigUpdate) : List (Nat × Option Nat) :=
  (u.add ++ u.modify.map (·.2)).flatMap (·.nrNeighbours)

end FiveGLean.TS36423.Global
