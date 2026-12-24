/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.MeasConfig
import FiveGLean.TS38331.MeasReporting

/-!
# TS 38.331 clause 5.5.4.1: evaluation of reporting criteria

For each measurement identity of `VarMeasConfig`: which cells, relay UEs,
resource pools and resources are applicable, and what an evaluation does with
its measurement reporting entry (first and further triggers, leaving,
periodical and special reports, expiry of the timers).

Whether an entry or leaving condition holds during `timeToTrigger` is an input;
the conditions themselves are in `FiveGLean.TS38331.MeasEvents` and
`FiveGLean.TS38331.MeasEventsMore`. The entry operations are those of
`FiveGLean.TS38331.MeasReporting`.
-/

namespace FiveGLean.TS38331.MeasEval

open FiveGLean.Spec
open MeasCfg (VarMeas MeasId MeasObject ReportType ObjRat)
open MeasTrig (Entry EventCfg T312Ctx addItems)

/-! ## Configuration -/

/-- The `eventId` of an event triggered or CLI event triggered report. -/
inductive Event where
  | a1 | a2 | a3 | a4 | a5 | a6 | a3H1 | a3H2 | a4H1 | a4H2 | a5H1 | a5H2
  | b1 | b2 | b1Utra | b2Utra
  | c1 | c2 | d1 | d2 | h1 | h2 | x1 | x2 | y1 | y2 | z1
  | cli
  deriving Repr, DecidableEq

/-- The fields of a reporting configuration that `VarMeasConfig` does not
keep. -/
structure Info where
  event : Event := .a3
  /-- A `reportConfigNR-SL`. -/
  sidelink : Bool := false
  /-- `cli-Periodical`, `cli-EventTriggered`, `rxTxPeriodical`. -/
  cliPeriodical : Bool := false
  cliEventTriggered : Bool := false
  rxTxPeriodical : Bool := false
  rssiConfig : Bool := false
  ulDelayValue : Bool := false
  ulExcessDelay : Bool := false
  useAllowedCellList : Bool := false
  useT312 : Bool := false
  numberOfTriggeringCells : Option Nat := none
  reportOnLeave : Bool := false
  enteringLeavingReport : Bool := false
  reportAmount : Nat := 1
  /-- `reportInterval`, in milliseconds. -/
  reportInterval : Nat := 1024
  /-- `reportOnBestCellChange`: 1 for `n1`, 2 for `n2`. -/
  bestCellChange : Option Nat := none
  cgiPci : Nat := 0
  sftdMeas : Bool := false
  sftdNeighMeas : Bool := false
  /-- `cellsForWhichToReportSFTD`. -/
  sftdCells : Option (List Nat) := none
  deriving Repr

/-- The `reportType`, with those `VarMeasConfig` does not distinguish. -/
inductive Kind where
  | periodical
  | eventTriggered
  | cgi
  | sftd (drxNeighMeas : Bool)
  | scellActivation
  | cliPeriodical
  | cliEventTriggered
  | rxTxPeriodical
  | other
  deriving Repr, DecidableEq

def kindOf (i : Info) (t : Option ReportType) : Kind :=
  if i.cliPeriodical then .cliPeriodical
  else if i.cliEventTriggered then .cliEventTriggered
  else if i.rxTxPeriodical then .rxTxPeriodical
  else match t with
    | some .periodical => .periodical
    | some .eventTriggered => .eventTriggered
    | some (.reportCgi _) => .cgi
    | some (.reportSftd drx) => .sftd drx
    | some .onScellActivation => .scellActivation
    | _ => .other

/-- What an evaluation is told about one identity. -/
structure Facts where
  /-- Cells, relay UEs or CLI resources detected for the measurement object. -/
  detected : List Nat := []
  /-- `rmtc-Config` resource, serving cell and serving relay. -/
  rmtcResource : Nat := 0
  serving : Nat := 0
  servingRelay : Nat := 0
  /-- The serving cells associated with other NR measurement objects, when
  they exist (events A3 and A5). -/
  otherServing : List Nat := []
  /-- The serving cell on the E-UTRA frequency, if any. -/
  eutraServing : Option Nat := none
  /-- Whether a PCI lies in an excluded or allowed range. -/
  inRange : Nat → Nat → Bool := fun range pci => range == pci
  /-- The relay UE fulfils the upper layer criteria. -/
  upperLayerOk : Nat → Bool := fun _ => true
  /-- The PSCell, NR or E-UTRA. -/
  psCell : Option Nat := none
  cliResources : List Nat := []
  rxTxResources : List Nat := []
  /-- Items that fulfil the entry condition, and listed items that fulfil the
  leaving condition, during `timeToTrigger`. -/
  entering : List Nat := []
  leaving : List Nat := []
  /-- The same for the events on the UE itself (D1, D2, H1, H2). -/
  positionEntering : Bool := false
  positionLeaving : Bool := false
  /-- A report was sent for one of the leaving items. -/
  reportedBefore : Bool := false
  t310Running : Bool := false
  t312Running : Bool := false
  resultAvailable : Bool := false
  periodicalExpired : Bool := false
  /-- The cells by the sorting quantity, and `reportedBestNeighbourCell`. -/
  sortedCells : List Nat := []
  reportedBest : List Nat := []
  /-- `SIB1` or `SystemInformationBlockType1` of the requested cell has been
  acquired; the requested NR cell is not transmitting `SIB1`. -/
  sib1Acquired : Bool := false
  notTransmittingSib1 : Bool := false
  t321Expired : Bool := false
  t322Expired : Bool := false
  /-- The SFTD quantity is available for every requested pair; the maximal
  reporting delay of TS 38.133 is reached. -/
  sftdAllPairs : Bool := false
  sftdMaxDelay : Bool := false

/-- What the first periodical report waits for. -/
inductive Wait where
  | rssiSamples
  | firstDrbResult
  | firstDrbResultPerThreshold
  | spCellAvailable
  | spCellAndStrongestAvailable
  | spCellAndCbrAvailable
  | anyCliResource
  deriving Repr, DecidableEq

inductive Act where
  /-- Initiate the measurement reporting procedure (5.5.5). -/
  | report
  /-- Initiate it once the awaited quantity is available. -/
  | reportWhen (w : Wait)
  | startT312
  | stopPeriodical
  | restartPeriodical (ms : Nat)
  | stopT321
  | stopT322
  /-- `cellsMetLeavingCond` as the report initiated by the same evaluation
  sees it; the cells are removed from the stored entry after it. -/
  | leavingCells (cells : List Nat)
  deriving Repr, DecidableEq

structure Outcome where
  entry : Option Entry
  acts : List Act := []
  deriving Repr, DecidableEq

/-- One identity: its configuration and what is known about it. -/
structure Id where
  info : Info
  kind : Kind
  object : MeasObject
  facts : Facts

/-! ## Applicable items -/

def isNr : ObjRat → Bool
  | .nr _ => true
  | _ => false

/-- Event triggered or periodical reporting. -/
def Id.eventOrPeriodical (c : Id) : Bool :=
  c.kind == .eventTriggered || c.kind == .periodical

def Id.event (c : Id) (es : List Event) : Bool :=
  c.kind == .eventTriggered && es.contains c.info.event

/-- Serving resource, serving cell or serving relay of an NR object. -/
@[req "REQ-38331-5.5.4.1-002" "REQ-38331-5.5.4.1-003" "REQ-38331-5.5.4.1-004"]
def servingApplicable (c : Id) : List Nat :=
  if c.eventOrPeriodical && isNr c.object.rat then
    (if c.info.rssiConfig then [c.facts.rmtcResource] else []) ++
      (if c.event [.a1, .a2] then [c.facts.serving] else []) ++
      (if c.event [.x2] then [c.facts.servingRelay] else [])
  else []

/-- Neighbouring cells of an NR object, for periodical reporting and the events
with neighbours; with A3 and A5 the other NR serving cells too. -/
@[req "REQ-38331-5.5.4.1-005" "REQ-38331-5.5.4.1-006"]
def neighbourApplicable (c : Id) : List Nat :=
  if c.eventOrPeriodical && isNr c.object.rat then
    (if c.event [.a3, .a5, .a3H1, .a3H2, .a5H1, .a5H2] then c.facts.otherServing else []) ++
      (if c.kind == .periodical || !c.event [.a1, .a2, .d1, .d2, .x2, .h1, .h2] then
        c.facts.detected.filter fun pci =>
          if c.info.useAllowedCellList then
            c.object.allowed.any fun r => c.facts.inRange r.2 pci
          else !c.object.excluded.any fun r => c.facts.inRange r.2 pci
      else [])
  else []

@[req "REQ-38331-5.5.4.1-007" "REQ-38331-5.5.4.1-008"]
def eutraApplicable (c : Id) : List Nat :=
  if c.eventOrPeriodical && c.object.rat == .eutra then
    (if c.event [.b1, .b2] then c.facts.eutraServing.toList else []) ++
      c.facts.detected.filter fun pci => !c.object.excluded.any fun r => c.facts.inRange r.2 pci
  else []

@[req "REQ-38331-5.5.4.1-009"]
def utraApplicable (c : Id) : List Nat :=
  if c.object.rat == .utraFdd && (c.event [.b1Utra, .b2Utra] || c.kind == .periodical) then
    c.facts.detected.filter fun pci => c.object.cells.any (·.1 == pci)
  else []

@[req "REQ-38331-5.5.4.1-010"]
def relayApplicable (c : Id) : List Nat :=
  if c.object.rat == .relayUe && (c.event [.y1, .y2, .z1] || c.kind == .periodical) then
    c.facts.detected.filter c.facts.upperLayerOk
  else []

@[req "REQ-38331-5.5.4.1-011"]
def cgiApplicable (c : Id) : List Nat :=
  if c.kind == .cgi then c.facts.detected.filter (· == c.info.cgiPci) else []

/-- SFTD: the PSCell, or NR neighbouring cells; `detected` is ordered by
decreasing strength. -/
@[req "REQ-38331-5.5.4.1-012" "REQ-38331-5.5.4.1-013" "REQ-38331-5.5.4.1-014"
  "REQ-38331-5.5.4.1-015"]
def sftdApplicable (c : Id) : List Nat :=
  match c.kind with
  | .sftd _ =>
    if isNr c.object.rat then
      if c.info.sftdMeas then c.facts.psCell.toList
      else if c.info.sftdNeighMeas then
        match c.info.sftdCells with
        | some cells => c.facts.detected.filter cells.contains
        | none =>
          (c.facts.detected.filter fun pci =>
            !c.object.excluded.any fun r => c.facts.inRange r.2 pci).take 3
      else []
    else if c.object.rat == .eutra && c.info.sftdMeas then c.facts.psCell.toList
    else []
  | _ => []

/-- All CLI or Rx-Tx resources of the object, or for NR sidelink the pools of
`tx-PoolMeasToAddModList`. -/
@[req "REQ-38331-5.5.4.1-016" "REQ-38331-5.5.4.1-017" "REQ-38331-5.5.4.1-018"]
def resourceApplicable (c : Id) : List Nat :=
  (if c.kind == .cliPeriodical || c.kind == .cliEventTriggered then c.facts.cliResources else [])
    ++ (if c.kind == .rxTxPeriodical then c.facts.rxTxResources else [])
    ++ (if c.info.sidelink then c.object.txPoolMeas.map (·.2) else [])

def applicable (c : Id) : List Nat :=
  servingApplicable c ++ neighbourApplicable c ++ eutraApplicable c ++ utraApplicable c ++
    relayApplicable c ++ cgiApplicable c ++ sftdApplicable c ++ resourceApplicable c

/-- The applicable items that fulfil the entry condition. -/
def Id.entering (c : Id) : List Nat := c.facts.entering.filter (applicable c).contains

/-! ## What the entry lists -/

/-- What an event is evaluated on. -/
inductive Items where
  | cells
  | relays
  | pools
  | ue
  deriving Repr, DecidableEq

def Id.items (c : Id) : Items :=
  if [.d1, .d2, .h1, .h2].contains c.info.event then .ue
  else if c.info.sidelink then .pools
  else if c.object.rat == .relayUe || c.info.event == .x2 then .relays
  else .cells

def Id.triggered (c : Id) (i : Items) : Bool := c.kind == .eventTriggered && c.items == i

private def t312Acts (c : Id) : List Act :=
  if c.info.useT312 && c.facts.t310Running && !c.facts.t312Running then [.startT312] else []

/-- Some entering item is not listed yet. -/
private def fresh (e : Entry) (items : List Nat) : Bool := !items.all e.triggered.contains

/-! ## Cells -/

/-- The first cells that fulfil the condition. -/
@[req "REQ-38331-5.5.4.1-019" "REQ-38331-5.5.4.1-020" "REQ-38331-5.5.4.1-021"
  "REQ-38331-5.5.4.1-022"]
def cellFirst (c : Id) (e : Option Entry) : Option Outcome :=
  if c.triggered .cells && c.info.numberOfTriggeringCells.isNone && !c.entering.isEmpty &&
      e.isNone then
    some ⟨some { triggered := c.entering, sent := 0 }, t312Acts c ++ [.report]⟩
  else none

/-- A first cell that triggers the event is reported. -/
@[req "REQ-38331-5.5.4.1-023"]
theorem cellFirst_reports (c : Id) (ht : c.triggered .cells = true)
    (hn : c.info.numberOfTriggeringCells = none) (he : c.entering ≠ []) :
    ∃ o, cellFirst c none = some o ∧ Act.report ∈ o.acts := by
  have : c.entering.isEmpty = false := by simpa using he
  refine ⟨_, by simp [cellFirst, ht, hn, this]; rfl, by simp⟩

/-- Cells not yet listed fulfil the condition. -/
@[req "REQ-38331-5.5.4.1-024" "REQ-38331-5.5.4.1-025" "REQ-38331-5.5.4.1-026"
  "REQ-38331-5.5.4.1-027"]
def cellFurther (c : Id) (e : Option Entry) : Option Outcome :=
  match e with
  | some old =>
    if c.triggered .cells && c.info.numberOfTriggeringCells.isNone && fresh old c.entering then
      some ⟨some { old with triggered := addItems old.triggered c.entering, sent := 0 },
        t312Acts c ++ [.report]⟩
    else none
  | none => none

/-- With `numberOfTriggeringCells`: the entry is created, the cells collected,
and a report initiated when the list first reaches that size. -/
@[req "REQ-38331-5.5.4.1-028" "REQ-38331-5.5.4.1-029" "REQ-38331-5.5.4.1-030"
  "REQ-38331-5.5.4.1-031"]
def cellCounting (c : Id) (e : Option Entry) : Option Outcome :=
  match c.info.numberOfTriggeringCells with
  | some n =>
    if c.triggered .cells && !c.entering.isEmpty then
      let r := MeasTrig.countingTrigger n e c.entering
      some ⟨some r.1, if r.2.contains .report then [.report] else []⟩
    else none
  | none => none

/-- The report of the counting case leaves exactly when the list, shorter than
`numberOfTriggeringCells` before, reaches it. -/
@[req "REQ-38331-5.5.4.1-032"]
theorem cellCounting_reports (c : Id) (e : Option Entry) (n : Nat)
    (hn : c.info.numberOfTriggeringCells = some n) (ht : c.triggered .cells = true)
    (he : c.entering ≠ []) :
    ∃ o, cellCounting c e = some o ∧ (Act.report ∈ o.acts ↔
      ¬n ≤ (e.getD {}).triggered.length ∧
        n ≤ (addItems (e.getD {}).triggered c.entering).length) := by
  have : c.entering.isEmpty = false := by simpa using he
  refine ⟨_, by simp [cellCounting, hn, ht, this]; rfl, ?_⟩
  unfold MeasTrig.countingTrigger
  dsimp only
  by_cases h1 : n ≤ (e.getD {}).triggered.length
  · simp [h1]
  · by_cases h2 : n ≤ (addItems (e.getD {}).triggered c.entering).length
    · simp [h1, h2]
    · simp [h1, h2]

/-- The listed items that fulfil the leaving condition. -/
private def gone (c : Id) (e : Entry) : List Nat := e.triggered.filter c.facts.leaving.contains

private def rest (c : Id) (e : Entry) : List Nat :=
  e.triggered.filter fun x => !c.facts.leaving.contains x

/-- Listed cells fulfil the leaving condition. -/
@[req "REQ-38331-5.5.4.1-033" "REQ-38331-5.5.4.1-034" "REQ-38331-5.5.4.1-035"
  "REQ-38331-5.5.4.1-036"]
def cellLeave (c : Id) (e : Option Entry) : Option Outcome :=
  match e with
  | some old =>
    if c.triggered .cells && !(gone c old).isEmpty then
      let met := if c.info.enteringLeavingReport then gone c old else []
      let report : List Act :=
        if c.info.reportOnLeave &&
            (c.info.numberOfTriggeringCells.isNone || c.facts.reportedBefore) then [.report]
        else []
      let kept : Entry := { old with triggered := rest c old, left := [] }
      some ⟨if kept.triggered.isEmpty then none else some kept,
        report ++ (if report.isEmpty || met.isEmpty then [] else [.leavingCells met]) ++
          (if kept.triggered.isEmpty then [.stopPeriodical] else [])⟩
    else none
  | none => none

/-- When the last cell leaves, the entry is removed and the periodical timer
stopped. -/
@[req "REQ-38331-5.5.4.1-037" "REQ-38331-5.5.4.1-038"]
theorem cellLeave_last (c : Id) (old : Entry) (ht : c.triggered .cells = true)
    (hne : old.triggered ≠ []) (hall : ∀ x ∈ old.triggered, x ∈ c.facts.leaving) :
    ∃ o, cellLeave c (some old) = some o ∧ o.entry = none ∧ Act.stopPeriodical ∈ o.acts := by
  have hr : rest c old = [] := by
    unfold rest
    rw [List.filter_eq_nil_iff]
    intro x hx
    simp [hall x hx]
  have hg : (gone c old).isEmpty = false := by
    have : gone c old = old.triggered := by
      unfold gone
      rw [List.filter_eq_self]
      intro x hx
      simpa using hall x hx
    rw [this]
    simpa using hne
  refine ⟨_, by simp [cellLeave, ht, hg]; rfl, ?_, ?_⟩ <;> simp [hr]

/-! ## Relay UEs, resource pools and events on the UE -/

private def itemsFirst (c : Id) (i : Items) (e : Option Entry) : Option Outcome :=
  if c.triggered i && !c.entering.isEmpty && e.isNone then
    some ⟨some { triggered := c.entering, sent := 0 }, [.report]⟩
  else none

private def itemsFurther (c : Id) (i : Items) (e : Option Entry) : Option Outcome :=
  match e with
  | some old =>
    if c.triggered i && fresh old c.entering then
      some ⟨some { old with triggered := addItems old.triggered c.entering, sent := 0 },
        [.report]⟩
    else none
  | none => none

private def itemsLeave (c : Id) (i : Items) (report : Bool) (e : Option Entry) : Option Outcome :=
  match e with
  | some old =>
    if c.triggered i && !(gone c old).isEmpty then
      some ⟨if (rest c old).isEmpty then none else some { old with triggered := rest c old },
        (if report then [.report] else []) ++
          (if (rest c old).isEmpty then [.stopPeriodical] else [])⟩
    else none
  | none => none

@[req "REQ-38331-5.5.4.1-039" "REQ-38331-5.5.4.1-040" "REQ-38331-5.5.4.1-041"
  "REQ-38331-5.5.4.1-042"]
def relayFirst (c : Id) (e : Option Entry) : Option Outcome := itemsFirst c .relays e

@[req "REQ-38331-5.5.4.1-043" "REQ-38331-5.5.4.1-044" "REQ-38331-5.5.4.1-045"]
def relayFurther (c : Id) (e : Option Entry) : Option Outcome := itemsFurther c .relays e

@[req "REQ-38331-5.5.4.1-046" "REQ-38331-5.5.4.1-047" "REQ-38331-5.5.4.1-048"
  "REQ-38331-5.5.4.1-049"]
def relayLeave (c : Id) (e : Option Entry) : Option Outcome :=
  itemsLeave c .relays c.info.reportOnLeave e

@[req "REQ-38331-5.5.4.1-050" "REQ-38331-5.5.4.1-051" "REQ-38331-5.5.4.1-052"
  "REQ-38331-5.5.4.1-053"]
def poolFirst (c : Id) (e : Option Entry) : Option Outcome := itemsFirst c .pools e

@[req "REQ-38331-5.5.4.1-054" "REQ-38331-5.5.4.1-055" "REQ-38331-5.5.4.1-056"]
def poolFurther (c : Id) (e : Option Entry) : Option Outcome := itemsFurther c .pools e

/-- A pool that leaves is removed without a report. -/
@[req "REQ-38331-5.5.4.1-057" "REQ-38331-5.5.4.1-058" "REQ-38331-5.5.4.1-059"]
def poolLeave (c : Id) (e : Option Entry) : Option Outcome := itemsLeave c .pools false e

/-- D1, D2, H1 and H2 concern the UE itself: the entry has no item list. -/
@[req "REQ-38331-5.5.4.1-060" "REQ-38331-5.5.4.1-061" "REQ-38331-5.5.4.1-062"]
def ueEnter (c : Id) (e : Option Entry) : Option Outcome :=
  if c.triggered .ue && c.facts.positionEntering && e.isNone then
    some ⟨some { sent := 0 }, [.report]⟩
  else none

@[req "REQ-38331-5.5.4.1-063" "REQ-38331-5.5.4.1-064" "REQ-38331-5.5.4.1-065"]
def ueLeave (c : Id) (e : Option Entry) : Option Outcome :=
  match e with
  | some _ =>
    if c.triggered .ue && c.facts.positionLeaving then
      some ⟨none, (if c.info.reportOnLeave then [.report] else []) ++ [.stopPeriodical]⟩
    else none
  | none => none

/-! ## Periodical reports -/

/-- The first result of a periodical report: the entry, and what the first
report waits for. -/
@[req "REQ-38331-5.5.4.1-069" "REQ-38331-5.5.4.1-070" "REQ-38331-5.5.4.1-071"
  "REQ-38331-5.5.4.1-072"]
def periodicalFirst (c : Id) (e : Option Entry) : Option Outcome :=
  if c.kind == .periodical && !c.info.sidelink && c.facts.resultAvailable && e.isNone then
    let w : Wait :=
      if c.info.rssiConfig then .rssiSamples
      else if c.info.ulDelayValue then .firstDrbResult
      else if c.info.ulExcessDelay then .firstDrbResultPerThreshold
      else if 1 < c.info.reportAmount then .spCellAvailable
      else .spCellAndStrongestAvailable
    some ⟨some { sent := 0 }, [.reportWhen w]⟩
  else none

/-- With an excess delay configuration the first report waits for the first
result of each configured DRB. -/
@[req "REQ-38331-5.5.4.1-073"]
theorem periodicalFirst_excess (c : Id) (hk : c.kind = .periodical)
    (hs : c.info.sidelink = false) (hr : c.facts.resultAvailable = true)
    (h1 : c.info.rssiConfig = false) (h2 : c.info.ulDelayValue = false)
    (h3 : c.info.ulExcessDelay = true) :
    periodicalFirst c none =
      some ⟨some { sent := 0 }, [.reportWhen .firstDrbResultPerThreshold]⟩ := by
  simp [periodicalFirst, hk, hs, hr, h1, h2, h3]

/-- Otherwise a `reportAmount` above 1 waits for the SpCell, and a single
report for the strongest cell too. -/
@[req "REQ-38331-5.5.4.1-074" "REQ-38331-5.5.4.1-075"]
theorem periodicalFirst_amount (c : Id) (hk : c.kind = .periodical)
    (hs : c.info.sidelink = false) (hr : c.facts.resultAvailable = true)
    (h1 : c.info.rssiConfig = false) (h2 : c.info.ulDelayValue = false)
    (h3 : c.info.ulExcessDelay = false) :
    periodicalFirst c none =
      some ⟨some { sent := 0 }, [.reportWhen (if 1 < c.info.reportAmount then .spCellAvailable
        else .spCellAndStrongestAvailable)]⟩ := by
  simp [periodicalFirst, hk, hs, hr, h1, h2, h3]

@[req "REQ-38331-5.5.4.1-076" "REQ-38331-5.5.4.1-077" "REQ-38331-5.5.4.1-078"]
def sidelinkPeriodical (c : Id) (e : Option Entry) : Option Outcome :=
  if c.kind == .periodical && c.info.sidelink && c.facts.resultAvailable && e.isNone then
    some ⟨some { sent := 0 }, [.reportWhen .spCellAndCbrAvailable]⟩
  else none

/-! ## CLI and Rx-Tx -/

private def cliTriggered (c : Id) : Bool := c.kind == .cliEventTriggered

/-- The first CLI resource that triggers the event. -/
@[req "REQ-38331-5.5.4.1-079" "REQ-38331-5.5.4.1-080" "REQ-38331-5.5.4.1-081"
  "REQ-38331-5.5.4.1-082"]
def cliFirst (c : Id) (e : Option Entry) : Option Outcome :=
  if cliTriggered c && !c.entering.isEmpty && e.isNone then
    some ⟨some { triggered := c.entering, sent := 0 }, [.report]⟩
  else none

/-- A further CLI resource. -/
@[req "REQ-38331-5.5.4.1-083" "REQ-38331-5.5.4.1-084" "REQ-38331-5.5.4.1-085"]
def cliFurther (c : Id) (e : Option Entry) : Option Outcome :=
  match e with
  | some old =>
    if cliTriggered c && fresh old c.entering then
      some ⟨some { old with triggered := addItems old.triggered c.entering, sent := 0 },
        [.report]⟩
    else none
  | none => none

@[req "REQ-38331-5.5.4.1-086" "REQ-38331-5.5.4.1-087" "REQ-38331-5.5.4.1-088"
  "REQ-38331-5.5.4.1-089"]
def cliLeave (c : Id) (e : Option Entry) : Option Outcome :=
  match e with
  | some old =>
    if cliTriggered c && !(gone c old).isEmpty then
      some ⟨if (rest c old).isEmpty then none else some { old with triggered := rest c old },
        (if c.info.reportOnLeave then [.report] else []) ++
          (if (rest c old).isEmpty then [.stopPeriodical] else [])⟩
    else none
  | none => none

@[req "REQ-38331-5.5.4.1-090" "REQ-38331-5.5.4.1-091" "REQ-38331-5.5.4.1-092"]
def cliPeriodical (c : Id) (e : Option Entry) : Option Outcome :=
  if c.kind == .cliPeriodical && c.facts.resultAvailable && e.isNone then
    some ⟨some { sent := 0 }, [.reportWhen .anyCliResource]⟩
  else none

@[req "REQ-38331-5.5.4.1-093" "REQ-38331-5.5.4.1-094" "REQ-38331-5.5.4.1-095"]
def rxTxPeriodical (c : Id) (e : Option Entry) : Option Outcome :=
  if c.kind == .rxTxPeriodical && c.facts.resultAvailable && e.isNone then
    some ⟨some { sent := 0 }, [.report]⟩
  else none

/-! ## Periodical timer -/

/-- The best cells are those of the last report, as `reportOnBestCellChange`
compares them. -/
def sameBest (n : Nat) (c : Id) (e : Entry) : Bool :=
  let cells := c.facts.sortedCells.filter e.triggered.contains
  if n == 2 && 1 < e.triggered.length then cells.take 2 == c.facts.reportedBest.take 2
  else cells.head? == c.facts.reportedBest.head?

/-- The periodical reporting timer expires. -/
@[req "REQ-38331-5.5.4.1-096" "REQ-38331-5.5.4.1-097" "REQ-38331-5.5.4.1-098"
  "REQ-38331-5.5.4.1-099"]
def periodicalExpiry (c : Id) (e : Option Entry) : Option Outcome :=
  match e with
  | some old =>
    if c.facts.periodicalExpired then
      match c.info.bestCellChange with
      | some n =>
        if c.kind == .eventTriggered && sameBest n c old then
          some ⟨some { old with sent := old.sent + 1 },
            if old.sent + 1 < c.info.reportAmount then
              [.restartPeriodical c.info.reportInterval] else []⟩
        else some ⟨some old, [.report]⟩
      | none => some ⟨some old, [.report]⟩
    else none
  | none => none

/-! ## SFTD, CGI and timers T321 and T322 -/

/-- SFTD reports: with `drx-SFTD-NeighMeas` on every requested NR pair, which
stops T322; otherwise also at the maximal reporting delay. -/
@[req "REQ-38331-5.5.4.1-100" "REQ-38331-5.5.4.1-101" "REQ-38331-5.5.4.1-102"
  "REQ-38331-5.5.4.1-103"]
def sftdReport (c : Id) (e : Option Entry) : Option Outcome :=
  match c.kind with
  | .sftd drx =>
    if isNr c.object.rat && drx then
      if c.facts.sftdAllPairs then some ⟨e, [.stopT322, .report]⟩ else none
    else if (isNr c.object.rat || c.object.rat == .eutra) &&
        (c.facts.sftdAllPairs || c.facts.sftdMaxDelay) then some ⟨e, [.report]⟩
    else none
  | _ => none

/-- CGI reporting once `SIB1` is acquired, or found not to be transmitted. -/
@[req "REQ-38331-5.5.4.1-104" "REQ-38331-5.5.4.1-105" "REQ-38331-5.5.4.1-106"
  "REQ-38331-5.5.4.1-107"]
def cgiAcquired (c : Id) (_e : Option Entry) : Option Outcome :=
  if c.kind == .cgi &&
      (c.facts.sib1Acquired || (isNr c.object.rat && c.facts.notTransmittingSib1)) then
    some ⟨some { sent := 0 }, [.stopT321, .report]⟩
  else none

@[req "REQ-38331-5.5.4.1-108" "REQ-38331-5.5.4.1-109" "REQ-38331-5.5.4.1-110"]
def t321Expiry (c : Id) (_e : Option Entry) : Option Outcome :=
  if c.facts.t321Expired then some ⟨some { sent := 0 }, [.report]⟩ else none

@[req "REQ-38331-5.5.4.1-111"]
def t322Expiry (c : Id) (e : Option Entry) : Option Outcome :=
  if c.facts.t322Expired then some ⟨e, [.report]⟩ else none

/-! ## The evaluation -/

private def apply (c : Id) (o : Outcome) (block : Id → Option Entry → Option Outcome) : Outcome :=
  match block c o.entry with
  | some n => ⟨n.entry, o.acts ++ n.acts⟩
  | none => o

/-- The entry, leaving, expiry and report blocks of one identity, in the order
of the clause. -/
def blocks : List (Id → Option Entry → Option Outcome) :=
  [cellFirst, cellFurther, cellCounting, cellLeave, relayFirst, relayFurther, relayLeave,
    poolFirst, poolFurther, poolLeave, ueEnter, ueLeave, periodicalFirst, sidelinkPeriodical,
    cliFirst, cliFurther, cliLeave, cliPeriodical, rxTxPeriodical, periodicalExpiry,
    sftdReport, cgiAcquired, t321Expiry, t322Expiry]

def evaluateId (c : Id) (e : Option Entry) : Outcome := blocks.foldl (apply c) ⟨e, []⟩

/-- The configuration of one identity, when its object and reporting
configuration are in `VarMeasConfig`. -/
def idOf (s : VarMeas) (info : Nat → Info) (facts : Nat → Facts) (m : MeasId) : Option Id :=
  match s.objects.find? (·.id == m.obj), s.reports.find? (·.id == m.report) with
  | some o, some r => some ⟨info r.id, kindOf (info r.id) (some r.type), o, facts m.id⟩
  | _, _ => none

/-- The evaluation of reporting criteria: once AS security is activated, for
each `measId` of `VarMeasConfig`. -/
@[req "REQ-38331-5.5.4.1-001"]
def evaluate (securityActivated : Bool) (s : VarMeas) (info : Nat → Info) (facts : Nat → Facts)
    (entries : Nat → Option Entry) : List (Nat × Outcome) :=
  if securityActivated then
    s.measIds.filterMap fun m =>
      (idOf s info facts m).map fun c => (m.id, evaluateId c (entries m.id))
  else []

/-- Fast unknown SCell activation reporting, on the indication from lower
layers. -/
@[req "REQ-38331-5.5.4.1-066" "REQ-38331-5.5.4.1-067" "REQ-38331-5.5.4.1-068"]
def scellActivation (securityActivated indication meetsRequirement : Bool) (s : VarMeas) :
    List (Nat × Outcome) :=
  if securityActivated && indication && meetsRequirement then
    (s.measIds.filter fun m =>
      s.reports.any fun r => r.id == m.report && r.type == .onScellActivation).map
        fun m => (m.id, ⟨some { sent := 0 }, [.report]⟩)
  else []

theorem nothing_before_security (s : VarMeas) (info : Nat → Info) (facts : Nat → Facts)
    (entries : Nat → Option Entry) : evaluate false s info facts entries = [] := rfl

/-! ## Examples -/

private def a3 (f : Facts) : Id := ⟨{}, .eventTriggered, { id := 1, rat := .nr false }, f⟩

#guard (evaluateId (a3 { detected := [3], entering := [3] }) none).acts = [.report]
#guard (evaluateId (a3 { detected := [3], entering := [3] })
  (some { triggered := [3] })).acts = []
-- A cell that is not applicable never triggers.
#guard (evaluateId (a3 { entering := [3] }) none).acts = []
#guard (evaluateId (a3 { leaving := [3] }) (some { triggered := [3] })).entry = none

end FiveGLean.TS38331.MeasEval
