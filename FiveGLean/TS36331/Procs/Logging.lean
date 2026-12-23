/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clauses 5.6.6 to 5.6.8 and 5.6.11: logged measurement configuration,
logging decisions and entry contents, mobility history

`FiveGLean/TS36331/LoggedMeas.lean` has the T330 machine; this module adds what
is stored from the configuration, when the UE logs, which cell an entry names
and how the mobility history grows.
-/

namespace FiveGLean.TS36331.Procs.Logging

/-! ## Storing the configuration (5.6.6.3) -/

/-- `plmn-IdentityList` of `VarLogMeasReport`: the RPLMN and the configured
PLMNs, if any. -/
@[req "REQ-36331-5.6.6.3-004" "REQ-36331-5.6.6.3-005"]
def reportPlmns (rplmn : Nat) (configured : Option (List Nat)) : List Nat :=
  rplmn :: configured.getD []

theorem rplmn_always_listed (r : Nat) (c : Option (List Nat)) : r ∈ reportPlmns r c := by
  simp [reportPlmns]

/-- The optional fields of `LoggedMeasurementConfiguration`. -/
structure Received where
  traceFields : List Nat
  targetMbsfnAreas : Option (List Nat) := none
  btNames : Option (List Nat) := none
  wlanNames : Option (List Nat) := none
  eventTrigger : Option Nat := none
  uncomBarPre : Option Nat := none
  sigLoggedType : Option Nat := none
  deriving Repr, DecidableEq

/-- `VarLogMeasConfig`. -/
structure VarConfig where
  targetMbsfnAreas : Option (List Nat) := none
  btNames : Option (List Nat) := none
  wlanNames : Option (List Nat) := none
  eventTrigger : Option Nat := none
  uncomBarPre : Option Nat := none
  deriving Repr, DecidableEq

/-- The configuration part of `VarLogMeasReport`. -/
structure VarReport where
  traceFields : List Nat := []
  sigLoggedType : Option Nat := none
  deriving Repr, DecidableEq

/-- The trace settings and the signalling type go into the report variable. -/
@[req "REQ-36331-5.6.6.3-006" "REQ-36331-5.6.6.3-013"]
def storeReport (r : Received) : VarReport := ⟨r.traceFields, r.sigLoggedType⟩

/-- The measurement settings go into the configuration variable. -/
@[req "REQ-36331-5.6.6.3-007" "REQ-36331-5.6.6.3-008" "REQ-36331-5.6.6.3-009"
  "REQ-36331-5.6.6.3-010"]
def storeConfig (r : Received) : VarConfig :=
  ⟨r.targetMbsfnAreas, r.btNames, r.wlanNames, r.eventTrigger, r.uncomBarPre⟩

@[req "REQ-36331-5.6.6.3-011"]
theorem storeConfig_keeps_uncomBarPre (r : Received) :
    (storeConfig r).uncomBarPre = r.uncomBarPre := rfl

/-! ## Release (5.6.6.4, 5.6.7) -/

/-- The logged measurement variables and T330. -/
structure Variables where
  config : Option VarConfig := none
  report : Option VarReport := none
  t330Running : Bool := false
  deriving Repr, DecidableEq

/-- At T330 expiry only the configuration is released. -/
@[req "REQ-36331-5.6.6.4-001"]
def onT330Expiry (v : Variables) : Variables := { v with config := none, t330Running := false }

theorem expiry_keeps_report (v : Variables) : (onT330Expiry v).report = v.report := rfl

/-- What triggers the release of logged measurements. -/
inductive DiscardCause where
  | otherRatConfiguration
  | powerOff
  | detach
  deriving Repr, DecidableEq

/-- A configuration from another RAT, power off and detach stop T330 and
release both variables. -/
@[req "REQ-36331-5.6.7.2-001" "REQ-36331-5.6.7.2-002" "REQ-36331-5.6.7.2-003"
  "REQ-36331-5.6.7.2-004"]
def discard (_cause : DiscardCause) (_v : Variables) : Variables := {}

theorem discard_releases_all (c : DiscardCause) (v : Variables) :
    discard c v = { config := none, report := none, t330Running := false } := rfl

/-! ## When the UE logs (5.6.8.2) -/

/-- Where the UE is. -/
inductive CellState where
  | campedNormally
  | connected
  | anyCellSelection
  deriving Repr, DecidableEq

/-- The event trigger of the configuration. -/
inductive Trigger where
  | periodic
  | outOfCoverage
  | eventL1 (met : Bool)
  deriving Repr, DecidableEq

/-- The conditions of a logging interval. -/
structure Situation where
  state : CellState
  rplmnListed : Bool
  /-- The cell is in the configured area, or there is no area configuration. -/
  inArea : Bool
  deriving Repr, DecidableEq

/-- Whether the UE logs in an interval while T330 runs, without MBSFN
logging. -/
@[req "REQ-36331-5.6.8.2-001" "REQ-36331-5.6.8.2-004" "REQ-36331-5.6.8.2-006"]
def logsInInterval (t330Running : Bool) (trigger : Trigger) (suspended : Bool)
    (s : Situation) : Bool :=
  t330Running && !suspended &&
  match trigger with
  | .outOfCoverage => s.state == .anyCellSelection
  | .eventL1 met => s.state == .campedNormally && s.rplmnListed && s.inArea && met
  | .periodic =>
    s.state == .anyCellSelection ||
      (s.state == .campedNormally && s.rplmnListed && s.inArea)

/-- With the out of coverage trigger, the UE also logs when it returns from any
cell selection to camped normally. -/
@[req "REQ-36331-5.6.8.2-005"]
def logsOnReturn (trigger : Trigger) (before after : Situation) : Bool :=
  trigger == .outOfCoverage && before.state == .anyCellSelection &&
    after.state == .campedNormally && after.rplmnListed && after.inArea

/-- The periodic trigger logs in any cell selection, and when camped in a listed
PLMN inside the area. -/
@[req "REQ-36331-5.6.8.2-007" "REQ-36331-5.6.8.2-008"]
theorem periodic_logs_iff (s : Situation) :
    logsInInterval true .periodic false s = true ↔
      s.state = .anyCellSelection ∨
        (s.state = .campedNormally ∧ s.rplmnListed = true ∧ s.inArea = true) := by
  simp [logsInInterval, and_assoc]

theorem suspended_logs_nothing (r : Bool) (t : Trigger) (s : Situation) :
    logsInInterval r t true s = false := by
  simp [logsInInterval]

/-- MBSFN logging: camped or connected, in a listed PLMN and area, for the
target areas from which the UE receives a service. -/
@[req "REQ-36331-5.6.8.2-002"]
def mbsfnAreasMeasured (targets receiving : List Nat) (s : Situation) : List Nat :=
  if s.state != .anyCellSelection && s.rplmnListed && s.inArea then
    targets.filter receiving.contains
  else []

/-- What IDC problems during the last interval do to the logging. -/
structure IdcEffect where
  includeInDeviceCoexDetected : Bool
  suspendFromNext : Bool
  suspendNow : Bool
  deriving Repr, DecidableEq

/-- With serving cell results already logged the entry is marked and logging
suspends from the next interval, otherwise it suspends at once. -/
@[req "REQ-36331-5.6.8.2-009" "REQ-36331-5.6.8.2-010" "REQ-36331-5.6.8.2-011"]
def idcEffect (detected servingResultsLogged : Bool) : IdcEffect :=
  if detected then
    if servingResultsLogged then ⟨true, true, false⟩ else ⟨false, false, true⟩
  else ⟨false, false, false⟩

/-! ## Entry contents (5.6.8.2) -/

/-- A WLAN access point or Bluetooth beacon and its RSSI. -/
structure Beacon where
  id : Nat
  rssi : Int
  deriving Repr, DecidableEq

/-- WLAN and Bluetooth results are listed in order of decreasing RSSI. -/
def byRssi (results : List Beacon) : List Beacon :=
  results.mergeSort fun a b => decide (b.rssi ≤ a.rssi)

theorem byRssi_sorted (l : List Beacon) :
    (byRssi l).Pairwise fun a b => b.rssi ≤ a.rssi := by
  have h := List.pairwise_mergeSort (le := fun a b : Beacon => decide (b.rssi ≤ a.rssi))
    (fun a b c hab hbc => by
      simp only [decide_eq_true_iff] at *
      omega)
    (fun a b => by
      simp only [Bool.or_eq_true, decide_eq_true_iff]
      omega) l
  simpa only [byRssi, decide_eq_true_iff] using h

theorem byRssi_perm (l : List Beacon) : (byRssi l).Perm l := List.mergeSort_perm _ _

/-- The position and short range results of a logged entry. -/
structure Details where
  coordinates : Option Nat
  wlan : List Beacon
  bluetooth : List Beacon
  deriving Repr, DecidableEq

/-- Detailed location and short range results that became available, the latter
only for a configured name list. -/
@[req "REQ-36331-5.6.8.2-013" "REQ-36331-5.6.8.2-014" "REQ-36331-5.6.8.2-015"]
def entryDetails (coordinates : Option Nat) (wlanConfigured btConfigured : Bool)
    (wlan bluetooth : List Beacon) : Details :=
  ⟨coordinates, if wlanConfigured then byRssi wlan else [],
    if btConfigured then byRssi bluetooth else []⟩

/-- The MBSFN entry: the results and BLER that became available, for the area
and carrier in which the UE receives. -/
structure MbsfnEntry where
  area : Nat
  carrier : Nat
  rsrpRsrq : Option (Int × Int)
  bler : Option Nat
  deriving Repr, DecidableEq

@[req "REQ-36331-5.6.8.2-016" "REQ-36331-5.6.8.2-017" "REQ-36331-5.6.8.2-018"]
def mbsfnEntry (area carrier : Nat) (results : Option (Int × Int)) (bler : Option Nat) :
    Option MbsfnEntry :=
  if results.isSome then some ⟨area, carrier, results, bler⟩ else none

/-- The cell whose identity and results an entry carries. -/
inductive ServingSource where
  | pcell
  | servingCell
  | lastLoggedCell
  | lastSuitableCell
  | allZeros
  | campedCell
  deriving Repr, DecidableEq

/-- In MBSFN logging: the PCell in RRC_CONNECTED, the serving cell in
RRC_IDLE. -/
@[req "REQ-36331-5.6.8.2-019" "REQ-36331-5.6.8.2-020" "REQ-36331-5.6.8.2-021"
  "REQ-36331-5.6.8.2-022"]
def mbsfnServingSource (connected : Bool) : ServingSource :=
  if connected then .pcell else .servingCell

/-- Without MBSFN logging: in any cell selection the last logged cell (periodic
logging), the last suitable cell, or zeros; otherwise the camped cell. -/
@[req "REQ-36331-5.6.8.2-024" "REQ-36331-5.6.8.2-025" "REQ-36331-5.6.8.2-026"
  "REQ-36331-5.6.8.2-027"]
def servingSource (state : CellState) (eventConfigured rplmnListed inArea : Bool) :
    ServingSource :=
  if state == .anyCellSelection then
    if !eventConfigured then .lastLoggedCell
    else if rplmnListed && inArea then .lastSuitableCell
    else .allZeros
  else .campedCell

/-- Zeros mark the identity and results as unavailable: in any cell selection,
with an event trigger, when the PLMN or area condition of the last suitable cell
fails. -/
@[req "REQ-36331-5.6.8.2-028"]
theorem zeros_iff (st : CellState) (e r a : Bool) :
    servingSource st e r a = .allZeros ↔
      st = .anyCellSelection ∧ e = true ∧ (r && a) = false := by
  cases st <;> cases e <;> cases r <;> cases a <;> simp [servingSource]

@[req "REQ-36331-5.6.8.2-029" "REQ-36331-5.6.8.2-030"]
theorem camped_cell_outside_selection (st : CellState) (e r a : Bool)
    (h : st ≠ .anyCellSelection) : servingSource st e r a = .campedCell := by
  unfold servingSource
  cases st <;> simp at h ⊢

/-- `anyCellSelectionDetected` marks that no suitable or acceptable cell was
found. -/
@[req "REQ-36331-5.6.8.2-023"]
def anyCellSelectionDetected (state : CellState) : Bool := state == .anyCellSelection

/-! ## Mobility history (5.6.11) -/

/-- How a visited cell is named. -/
inductive VisitedCellId where
  | global (cgi : Nat)
  | physical (pci frequency : Nat)
  | outsideEutra
  deriving Repr, DecidableEq

/-- The global cell identity when available, else the PCI and carrier. -/
@[req "REQ-36331-5.6.11.2-002" "REQ-36331-5.6.11.2-003"]
def visitedCellId (cgi : Option Nat) (pci frequency : Nat) : VisitedCellId :=
  match cgi with
  | some g => .global g
  | none => .physical pci frequency

/-- An entry of `VarMobilityHistoryReport`. -/
structure HistoryEntry where
  cell : VisitedCellId
  timeSpent : Nat
  deriving Repr, DecidableEq

/-- Add an entry, removing the oldest one when the report is full. -/
@[req "REQ-36331-5.6.11.2-001"]
def addEntry {α : Type} (capacity : Nat) (history : List α) (e : α) : List α :=
  (history ++ [e]).drop (history.length + 1 - capacity)

theorem addEntry_bounded {α : Type} (c : Nat) (h : List α) (e : α) :
    (addEntry c h e).length ≤ c := by
  simp only [addEntry, List.length_drop, List.length_append, List.length_singleton]
  omega

theorem addEntry_keeps_new {α : Type} (c : Nat) (hc : 0 < c) (h : List α) (e : α) :
    (addEntry c h e).getLast? = some e := by
  unfold addEntry
  rw [List.getLast?_drop]
  have : ¬(h ++ [e]).length ≤ h.length + 1 - c := by
    simp only [List.length_append, List.length_singleton]
    omega
  rw [ite_eq_right this]
  simp

/-- The entry for the cell that is left carries the time spent in it. -/
@[req "REQ-36331-5.6.11.2-004"]
def leftCellEntry (cgi : Option Nat) (pci frequency entered now : Nat) : HistoryEntry :=
  ⟨visitedCellId cgi pci frequency, now - entered⟩

/-- On entering E-UTRA again, an entry carries the time spent outside it. -/
@[req "REQ-36331-5.6.11.2-005"]
def outsideEntry (left now : Nat) : HistoryEntry := ⟨.outsideEutra, now - left⟩

end FiveGLean.TS36331.Procs.Logging
