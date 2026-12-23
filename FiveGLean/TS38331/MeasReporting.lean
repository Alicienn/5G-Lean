/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.5.4.1: reporting triggers

Which cells are applicable to a measurement identity, and the life of its
measurement reporting entry: when it is created, which cells it lists, when a
report is triggered and when the entry disappears.

The entry and leaving conditions themselves are in `FiveGLean.TS38331.MeasEvents`
and `FiveGLean.TS38331.MeasEventsMore`; here the lists of items (cells, relay
UEs, resource pools) that fulfil them are inputs.
-/

namespace FiveGLean.TS38331.MeasTrig

open FiveGLean.Spec

/-! ## Applicable cells -/

/-- What the reporting configuration of an NR object asks for. -/
inductive Scope where
  /-- Events A1 and A2. -/
  | servingOnly
  /-- Event X2. -/
  | servingRelayOnly
  /-- Periodical reporting, and the events with neighbours. -/
  | neighbours
  /-- Events A3 and A5: the serving cells of the other NR objects are
  neighbours too. -/
  | neighboursAndServing (otherServing : List Nat)
  deriving Repr, DecidableEq

/-- The cell lists of an NR measurement object. -/
structure CellLists where
  useAllowedList : Bool := false
  allowed : List Nat := []
  excluded : List Nat := []
  deriving Repr

/-- Whether a detected neighbour cell is applicable: in the allow list when
`useAllowedCellList` is set, not in the exclude list otherwise. -/
def CellLists.admits (l : CellLists) (pci : Nat) : Bool :=
  if l.useAllowedList then l.allowed.contains pci else !l.excluded.contains pci

@[req "REQ-38331-5.5.4.1-005" "REQ-38331-5.5.4.1-006"]
def neighbourCells (l : CellLists) (detected : List Nat) : List Nat := detected.filter l.admits

/-- The applicable cells of an NR object. -/
@[req "REQ-38331-5.5.4.1-003" "REQ-38331-5.5.4.1-004"]
def applicableNr (scope : Scope) (l : CellLists) (serving relay : Nat) (detected : List Nat) :
    List Nat :=
  match scope with
  | .servingOnly => [serving]
  | .servingRelayOnly => [relay]
  | .neighbours => neighbourCells l detected
  | .neighboursAndServing other => other ++ neighbourCells l detected

theorem other_serving_cell_is_neighbour (l : CellLists) (serving relay c : Nat)
    (other d : List Nat) (h : c ∈ other) :
    c ∈ applicableNr (.neighboursAndServing other) l serving relay d :=
  List.mem_append_left _ h

/-- With `useAllowedCellList`, only listed cells are reported on. -/
theorem allow_list_restricts (l : CellLists) (serving relay : Nat) (d : List Nat)
    (h : l.useAllowedList = true) :
    ∀ c ∈ applicableNr .neighbours l serving relay d, c ∈ l.allowed := by
  intro c hc
  simpa [applicableNr, neighbourCells, CellLists.admits, h] using (List.mem_filter.mp hc).2

/-- Without it, an excluded cell never becomes applicable. -/
theorem excluded_never_applicable (l : CellLists) (serving relay c : Nat) (d : List Nat)
    (h : l.useAllowedList = false) (hc : c ∈ l.excluded) :
    c ∉ applicableNr .neighbours l serving relay d := by
  intro hm
  have := (List.mem_filter.mp hm).2
  simp [CellLists.admits, h, hc] at this

/-- With `measRSSI-ReportConfig`, the resource of `rmtc-Config` is applicable. -/
@[req "REQ-38331-5.5.4.1-002"]
def applicableRssi (hasRssiReportConfig : Bool) (rmtcResource : Nat) : List Nat :=
  if hasRssiReportConfig then [rmtcResource] else []

/-- E-UTRA objects: the serving cell of the frequency counts as a neighbour for
B1 and B2, and detected cells that are not excluded are applicable. -/
@[req "REQ-38331-5.5.4.1-007" "REQ-38331-5.5.4.1-008"]
def applicableEutra (interRatEvent : Bool) (serving : Option Nat) (excluded detected : List Nat) :
    List Nat :=
  (if interRatEvent then serving.toList else []) ++
    detected.filter (fun c => !excluded.contains c)

/-- UTRA-FDD: only the listed cells. -/
@[req "REQ-38331-5.5.4.1-009"]
def applicableUtra (listed detected : List Nat) : List Nat := detected.filter listed.contains

/-- L2 U2N Relay UEs that fulfil the criteria of upper layers. -/
@[req "REQ-38331-5.5.4.1-010"]
def applicableRelays (upperLayerOk : Nat → Bool) (detected : List Nat) : List Nat :=
  detected.filter upperLayerOk

/-- CGI reporting: the cell with the requested PCI. -/
@[req "REQ-38331-5.5.4.1-011"]
def applicableCgi (cellForWhichToReportCgi : Nat) (detected : List Nat) : List Nat :=
  detected.filter (· == cellForWhichToReportCgi)

/-- SFTD towards a configured PSCell (NR or E-UTRA). -/
@[req "REQ-38331-5.5.4.1-012" "REQ-38331-5.5.4.1-015"]
def applicableSftdPscell (reportSftdMeas : Bool) (pscell : Nat) : List Nat :=
  if reportSftdMeas then [pscell] else []

/-- SFTD towards NR neighbours: the listed cells, or the three strongest that
are not excluded. `detected` is ordered by decreasing strength. -/
@[req "REQ-38331-5.5.4.1-013" "REQ-38331-5.5.4.1-014"]
def applicableSftdNeighbours (listed : Option (List Nat)) (excluded detected : List Nat) :
    List Nat :=
  match listed with
  | some l => detected.filter l.contains
  | none => (detected.filter fun c => !excluded.contains c).take 3

theorem sftd_without_list_at_most_three (excluded detected : List Nat) :
    (applicableSftdNeighbours none excluded detected).length ≤ 3 :=
  List.length_take_le _ _

/-- What the report type measures besides cells. -/
inductive ResourceKind where
  | cli
  | rxTx
  | sidelinkPool
  deriving Repr, DecidableEq

structure ObjectResources where
  cli : List Nat := []
  rxTx : List Nat := []

/-- All CLI or Rx-Tx resources of the measurement object, or the pools of
`tx-PoolMeasToAddModList` for sidelink. -/
@[req "REQ-38331-5.5.4.1-016" "REQ-38331-5.5.4.1-017" "REQ-38331-5.5.4.1-018"]
def applicableResources (kind : ResourceKind) (object : ObjectResources)
    (txPoolMeasList : List Nat) : List Nat :=
  match kind with
  | .cli => object.cli
  | .rxTx => object.rxTx
  | .sidelinkPool => txPoolMeasList

/-! ## Measurement reporting entries -/

/-- The measurement reporting entry of one `measId`. -/
structure Entry where
  /-- `cellsTriggeredList` (or the relay or pool list). -/
  triggered : List Nat := []
  /-- `numberOfReportsSent`. -/
  sent : Nat := 0
  /-- `cellsMetLeavingCond`. -/
  left : List Nat := []
  deriving Repr, DecidableEq

/-- Instructions that accompany a change of the entry. -/
inductive Out where
  | report
  | startT312
  | stopPeriodicalTimer
  deriving Repr, DecidableEq

/-- The reporting configuration fields the entry depends on. -/
structure EventCfg where
  useT312 : Bool := false
  numberOfTriggeringCells : Option Nat := none
  reportOnLeave : Bool := false
  enteringLeavingReport : Bool := false
  deriving Repr

/-- The state of T310 and T312 of the corresponding SpCell. -/
structure T312Ctx where
  t310Running : Bool := false
  t312Running : Bool := false
  deriving Repr

private def t312Start (cfg : EventCfg) (t : T312Ctx) : List Out :=
  if cfg.useT312 && t.t310Running && !t.t312Running then [.startT312] else []

/-- The first cells that fulfil the entry condition. -/
@[req "REQ-38331-5.5.4.1-019" "REQ-38331-5.5.4.1-020" "REQ-38331-5.5.4.1-021"
  "REQ-38331-5.5.4.1-022"]
def firstTrigger (cfg : EventCfg) (t : T312Ctx) (cells : List Nat) : Entry × List Out :=
  ({ triggered := cells }, t312Start cfg t ++ [.report])

/-- The list with the items it does not contain yet. -/
def addItems (listed new : List Nat) : List Nat :=
  listed ++ new.filter fun c => !listed.contains c

theorem mem_addItems (listed new : List Nat) (c : Nat) :
    c ∈ addItems listed new ↔ c ∈ listed ∨ c ∈ new := by
  by_cases h : c ∈ listed <;> simp [addItems, h]

/-- Cells not yet listed fulfil the condition while the entry exists: they are
listed and the report count starts again. -/
@[req "REQ-38331-5.5.4.1-024" "REQ-38331-5.5.4.1-025" "REQ-38331-5.5.4.1-026"
  "REQ-38331-5.5.4.1-027"]
def furtherTrigger (cfg : EventCfg) (t : T312Ctx) (e : Entry) (cells : List Nat) :
    Entry × List Out :=
  if cells.all e.triggered.contains then (e, [])
  else ({ e with triggered := addItems e.triggered cells, sent := 0 }, t312Start cfg t ++ [.report])

/-- With `numberOfTriggeringCells`: collect cells, and report when the list
first reaches that size. -/
@[req "REQ-38331-5.5.4.1-028" "REQ-38331-5.5.4.1-029" "REQ-38331-5.5.4.1-030"
  "REQ-38331-5.5.4.1-031"]
def countingTrigger (n : Nat) (e : Option Entry) (cells : List Nat) : Entry × List Out :=
  let old := e.getD {}
  let new := addItems old.triggered cells
  if n ≤ old.triggered.length then ({ old with triggered := new }, [])
  else if n ≤ new.length then ({ old with triggered := new, sent := 0 }, [.report])
  else ({ old with triggered := new }, [])

/-- Cells fulfil the entry condition for the event. -/
@[req "REQ-38331-5.5.4.1-023" "REQ-38331-5.5.4.1-032"]
def onEnter (cfg : EventCfg) (t : T312Ctx) (e : Option Entry) (cells : List Nat) :
    Entry × List Out :=
  match cfg.numberOfTriggeringCells, e with
  | some n, e => countingTrigger n e cells
  | none, none => firstTrigger cfg t cells
  | none, some old => furtherTrigger cfg t old cells

/-- An entry without cells is removed and its periodical timer stopped. -/
@[req "REQ-38331-5.5.4.1-037" "REQ-38331-5.5.4.1-038"]
def dropIfEmpty (e : Entry) : Option Entry × List Out :=
  if e.triggered.isEmpty then (none, [.stopPeriodicalTimer]) else (some e, [])

/-- Cells fulfil the leaving condition. `reportedBefore` says whether a report
was sent for one of them. -/
@[req "REQ-38331-5.5.4.1-033" "REQ-38331-5.5.4.1-034" "REQ-38331-5.5.4.1-035"
  "REQ-38331-5.5.4.1-036"]
def onLeave (cfg : EventCfg) (e : Entry) (leaving : List Nat) (reportedBefore : Bool) :
    Option Entry × List Out :=
  let kept := e.triggered.filter fun c => !leaving.contains c
  let report : List Out :=
    if e.triggered.any leaving.contains && cfg.reportOnLeave &&
      (cfg.numberOfTriggeringCells.isNone || reportedBefore) then [.report]
    else []
  let after := dropIfEmpty { e with triggered := kept, left := [] }
  (after.1, report ++ after.2)

/-- The cells listed in `cellsMetLeavingCond` for the report that the leaving
condition triggers. -/
def metLeaving (cfg : EventCfg) (leaving : List Nat) : List Nat :=
  if cfg.enteringLeavingReport then leaving else []

/-- Every cell that entered is listed afterwards. -/
theorem onEnter_lists (cfg : EventCfg) (t : T312Ctx) (e : Option Entry) (cells : List Nat) :
    ∀ c ∈ cells, c ∈ (onEnter cfg t e cells).1.triggered := by
  intro c hc
  have added (l : List Nat) : c ∈ addItems l cells := (mem_addItems _ _ _).mpr (.inr hc)
  unfold onEnter countingTrigger firstTrigger furtherTrigger
  split
  · dsimp only
    split
    · exact added _
    · split <;> exact added _
  · exact hc
  · split
    · next h => exact List.contains_iff_mem.mp (List.all_eq_true.mp h c hc)
    · exact added _

/-- With `numberOfTriggeringCells`, a report only leaves when the list has at
least that many cells. -/
theorem counting_report_needs_enough (n : Nat) (e : Option Entry) (cells : List Nat)
    (h : Out.report ∈ (countingTrigger n e cells).2) :
    n ≤ (countingTrigger n e cells).1.triggered.length := by
  unfold countingTrigger at h ⊢
  dsimp only at h ⊢
  by_cases h1 : n ≤ (e.getD {}).triggered.length
  · simp only [h1, ite_true] at h
    cases h
  · by_cases h2 : n ≤ (addItems (e.getD {}).triggered cells).length
    · simp only [h1, h2, ite_true, ite_false]
    · simp only [h1, h2, ite_false] at h
      cases h

/-- Without it, entering cells that are not listed yet are reported. -/
theorem entry_reports (cfg : EventCfg) (t : T312Ctx) (e : Option Entry) (cells : List Nat)
    (h : cfg.numberOfTriggeringCells = none)
    (fresh : ∀ old, e = some old → cells.all old.triggered.contains = false) :
    Out.report ∈ (onEnter cfg t e cells).2 := by
  cases e with
  | none => simp [onEnter, h, firstTrigger]
  | some old => simp [onEnter, h, furtherTrigger, fresh old rfl]

/-- When all cells leave, the entry is gone and the periodical timer stops. -/
theorem all_leave_removes (cfg : EventCfg) (e : Entry) (leaving : List Nat) (b : Bool)
    (h : ∀ c ∈ e.triggered, c ∈ leaving) :
    (onLeave cfg e leaving b).1 = none ∧ Out.stopPeriodicalTimer ∈ (onLeave cfg e leaving b).2 := by
  have hk : (e.triggered.filter fun c => !leaving.contains c) = [] := by
    rw [List.filter_eq_nil_iff]
    intro c hc
    simp [h c hc]
  unfold onLeave
  dsimp only
  rw [hk]
  simp [dropIfEmpty]

/-- Leaving only removes cells. -/
theorem onLeave_subset (cfg : EventCfg) (e e' : Entry) (leaving : List Nat) (b : Bool)
    (h : (onLeave cfg e leaving b).1 = some e') :
    ∀ c ∈ e'.triggered, c ∈ e.triggered ∧ c ∉ leaving := by
  unfold onLeave dropIfEmpty at h
  dsimp only at h
  split at h
  · simp at h
  · simp only [Option.some.injEq] at h
    subst h
    intro c hc
    have := List.mem_filter.mp hc
    exact ⟨this.1, by simpa using this.2⟩

/-! ## Relay UEs, resource pools and position events -/

@[req "REQ-38331-5.5.4.1-039" "REQ-38331-5.5.4.1-040" "REQ-38331-5.5.4.1-041"
  "REQ-38331-5.5.4.1-042"]
def relayFirst (relays : List Nat) : Entry × List Out := ({ triggered := relays }, [.report])

private def furtherItems (e : Entry) (items : List Nat) : Entry × List Out :=
  if items.all e.triggered.contains then (e, [])
  else ({ e with triggered := addItems e.triggered items, sent := 0 }, [.report])

private def removeItems (report : Bool) (e : Entry) (leaving : List Nat) :
    Option Entry × List Out :=
  let after := dropIfEmpty { e with triggered := e.triggered.filter fun c => !leaving.contains c }
  (after.1, (if report && e.triggered.any leaving.contains then [.report] else []) ++ after.2)

/-- Relay UEs not yet listed fulfil the condition. -/
@[req "REQ-38331-5.5.4.1-043" "REQ-38331-5.5.4.1-044" "REQ-38331-5.5.4.1-045"]
def relayFurther (e : Entry) (relays : List Nat) : Entry × List Out := furtherItems e relays

/-- Listed relay UEs fulfil the leaving condition: reported with
`reportOnLeave`. -/
@[req "REQ-38331-5.5.4.1-046" "REQ-38331-5.5.4.1-047" "REQ-38331-5.5.4.1-048"
  "REQ-38331-5.5.4.1-049"]
def relayLeave (reportOnLeave : Bool) (e : Entry) (leaving : List Nat) :
    Option Entry × List Out :=
  removeItems reportOnLeave e leaving

@[req "REQ-38331-5.5.4.1-050" "REQ-38331-5.5.4.1-051" "REQ-38331-5.5.4.1-052"
  "REQ-38331-5.5.4.1-053"]
def poolFirst (pools : List Nat) : Entry × List Out := ({ triggered := pools }, [.report])

/-- Resource pools not yet listed fulfil the condition. -/
@[req "REQ-38331-5.5.4.1-054" "REQ-38331-5.5.4.1-055" "REQ-38331-5.5.4.1-056"]
def poolFurther (e : Entry) (pools : List Nat) : Entry × List Out := furtherItems e pools

/-- A pool that leaves is removed without a report. -/
@[req "REQ-38331-5.5.4.1-057" "REQ-38331-5.5.4.1-058" "REQ-38331-5.5.4.1-059"]
def poolLeave (e : Entry) (leaving : List Nat) : Option Entry × List Out :=
  removeItems false e leaving

/-- D1, D2, H1 and H2 concern the UE itself: the entry has no item list. -/
@[req "REQ-38331-5.5.4.1-060" "REQ-38331-5.5.4.1-061" "REQ-38331-5.5.4.1-062"]
def positionEnter (e : Option Entry) : Entry × List Out :=
  match e with
  | none => ({}, [.report])
  | some old => (old, [])

@[req "REQ-38331-5.5.4.1-063" "REQ-38331-5.5.4.1-064" "REQ-38331-5.5.4.1-065"]
def positionLeave (reportOnLeave : Bool) (_e : Entry) : Option Entry × List Out :=
  (none, (if reportOnLeave then [.report] else []) ++ [.stopPeriodicalTimer])

/-- Fast unknown SCell activation reporting. -/
@[req "REQ-38331-5.5.4.1-066" "REQ-38331-5.5.4.1-067" "REQ-38331-5.5.4.1-068"]
def scellActivation (securityActivated configured meetsRequirement : Bool) :
    Option (Entry × List Out) :=
  if securityActivated && configured && meetsRequirement then some ({}, [.report]) else none

/-- No reporting entry is triggered before AS security is activated. -/
@[req "REQ-38331-5.5.4.1-001"]
def evaluate (securityActivated : Bool) (cfg : EventCfg) (t : T312Ctx) (e : Option Entry)
    (cells : List Nat) : Option (Entry × List Out) :=
  if securityActivated && !cells.isEmpty then some (onEnter cfg t e cells) else none

theorem nothing_before_security (cfg : EventCfg) (t : T312Ctx) (e : Option Entry)
    (cells : List Nat) : evaluate false cfg t e cells = none := rfl

/-! ## Examples -/

#guard (onEnter {} {} none [3]).2 = [.report]
#guard (onEnter { numberOfTriggeringCells := some 2 } {} none [3]).2 = []
#guard (onEnter { numberOfTriggeringCells := some 2 } {} (some { triggered := [3] }) [4]).2
  = [.report]
#guard (onLeave { reportOnLeave := true } { triggered := [3] } [3] true).2
  = [.report, .stopPeriodicalTimer]
#guard (onEnter {} {} (some { triggered := [3] }) [3]).2 = []
#guard (onLeave { reportOnLeave := true } { triggered := [3] } [4] true).2 = []
#guard (relayFurther { triggered := [3], sent := 2 } [3, 4]).1.triggered = [3, 4]
#guard applicableNr .neighbours { excluded := [5] } 1 2 [4, 5] = [4]

end FiveGLean.TS38331.MeasTrig
