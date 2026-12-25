/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.SuccessHoContent

/-!
# TS 38.331 clause 5.7.10: UE information

The reports the UE keeps and hands over when the network asks
(`UEInformationRequest` and `UEInformationResponse`), the random access report
and the successful handover and PSCell change reports. A stored report leaves
the UE only after lower layers confirm the delivery of the response.
-/

namespace FiveGLean.TS38331.UeInfo

open FiveGLean.Spec

/-! ## A stored report (5.7.10.3) -/

structure Report where
  /-- The time of the event, for `timeSinceFailure` and the like. -/
  at_ : Nat
  /-- The PLMNs under which it may be reported. -/
  plmns : List Nat
  content : Nat
  deriving Repr, DecidableEq

/-- What goes in the response: asked for, stored, and the registered PLMN is
among the stored ones. A stored report of that kind is then copied. -/
@[req "REQ-38331-5.7.10.3-001"]
def included (securityActivated requested : Bool) (rplmn : Nat) (s : Option Report) :
    Option Report :=
  s.filter fun r => securityActivated && requested && r.plmns.contains rplmn

/-- The variable once the response's fate is known. -/
def afterResponse (delivered : Bool) (sent s : Option Report) : Option Report :=
  if delivered && sent.isSome then none else s

/-- Nothing is lost without a confirmed delivery. -/
theorem kept_without_delivery (sent s : Option Report) : afterResponse false sent s = s := rfl

/-- A delivered report is not sent again. -/
theorem not_sent_twice (sec req : Bool) (p : Nat) (s : Option Report)
    (h : (included sec req p s).isSome) :
    included sec req p (afterResponse true (included sec req p s) s) = none := by
  have gone : afterResponse true (included sec req p s) s = none := by
    simp [afterResponse, h]
  rw [gone]
  rfl

/-- The stored reports of the UE. -/
structure Reports where
  ra : Option Report := none
  rlf : Option Report := none
  rlfEutra : Option Report := none
  connEstFail : Option Report := none
  successHo : Option Report := none
  successPsCell : Option Report := none
  deriving Repr, DecidableEq

/-- Which reports the response carried. -/
structure Carried where
  ra : Bool := false
  rlf : Bool := false
  rlfEutra : Bool := false
  connEstFail : Bool := false
  successHo : Bool := false
  successPsCell : Bool := false

private def discardIf (b : Bool) (r : Option Report) : Option Report := if b then none else r

/-- A random access, radio link failure or connection establishment failure
report is discarded once its delivery is confirmed. -/
@[req "REQ-38331-5.7.10.3-024" "REQ-38331-5.7.10.3-027" "REQ-38331-5.7.10.3-031"]
def discardFailureReports (delivered : Bool) (c : Carried) (v : Reports) : Reports :=
  { v with
    ra := discardIf (delivered && c.ra) v.ra, rlf := discardIf (delivered && c.rlf) v.rlf,
    rlfEutra := discardIf (delivered && c.rlfEutra) v.rlfEutra,
    connEstFail := discardIf (delivered && c.connEstFail) v.connEstFail }

/-- The same for the successful handover and PSCell change reports. -/
@[req "REQ-38331-5.7.10.3-047" "REQ-38331-5.7.10.3-049"]
def discardSuccessReports (delivered : Bool) (c : Carried) (v : Reports) : Reports :=
  { v with
    successHo := discardIf (delivered && c.successHo) v.successHo,
    successPsCell := discardIf (delivered && c.successPsCell) v.successPsCell }

theorem failure_reports_kept_without_delivery (c : Carried) (v : Reports) :
    discardFailureReports false c v = v := rfl

theorem nothing_without_security (req : Bool) (p : Nat) (s : Option Report) :
    included false req p s = none := by
  cases s <;> simp [included, Option.filter]

/-- `timeSinceFailure`: for a report that goes in the response, the time
elapsed since the failure. -/
@[req "REQ-38331-5.7.10.3-025" "REQ-38331-5.7.10.3-032"]
def timeSinceFailure (securityActivated requested : Bool) (rplmn now : Nat)
    (s : Option Report) : Option Nat :=
  (included securityActivated requested rplmn s).map fun r => now - r.at_

inductive RlfContent where
  | nr (timeSinceFailure : Nat) (report : Report)
  | eutra (timeSinceFailure failedPCellIdEutra : Nat) (measResult : Report)
  deriving Repr, DecidableEq

/-- The NR radio link failure report has priority; else the E-UTRA one, by a
UE that can report across RATs, with the PCell of that failure. -/
@[req "REQ-38331-5.7.10.3-028" "REQ-38331-5.7.10.3-029" "REQ-38331-5.7.10.3-030"]
def rlfContent (securityActivated requested : Bool) (rplmn now : Nat) (crossRat : Bool)
    (nr : Option Report) (eutra : Option (Nat × Report)) : Option RlfContent :=
  match included securityActivated requested rplmn nr with
  | some r => some (.nr (now - r.at_) r)
  | none =>
    if crossRat then
      eutra.bind fun e =>
        (included securityActivated requested rplmn (some e.2)).map fun r =>
          .eutra (now - r.at_) e.1 r
    else none

/-! ### Idle and reselection measurements -/

structure IdleResult where
  frequency : Nat
  stillValid : Bool
  deriving Repr, DecidableEq

structure SentResult where
  frequency : Nat
  validityStatus : Option Nat
  deriving Repr, DecidableEq

/-- What a `UEInformationRequest` asks for. -/
structure Request where
  idleModeMeasurement : Bool := false
  validatedMeasurements : Bool := false
  reselectionMeasurement : Bool := false
  logMeasReport : Bool := false
  csiLogMeasReport : Bool := false
  raReport : Bool := false
  mobilityHistory : Bool := false
  successHo : Bool := false
  flightPathInfo : Bool := false
  deriving Repr, DecidableEq

/-- Only the valid results when validated ones are asked for and a validity
duration is stored, each with that duration as validity status; else all of
them, without one. -/
def validatedOnly (validatedRequested : Bool) (validityDuration : Option Nat)
    (rs : List IdleResult) : List SentResult :=
  match validatedRequested, validityDuration with
  | true, some d => (rs.filter (·.stillValid)).map fun r => ⟨r.frequency, some d⟩
  | _, _ => rs.map fun r => ⟨r.frequency, none⟩

/-- `VarMeasIdleReport`: the E-UTRA and the NR idle results are kept apart. -/
structure IdleReport where
  measReportIdleEUTRA : List IdleResult := []
  measReportIdleNR : List IdleResult := []
  deriving Repr, DecidableEq

structure IdleResponse where
  measResultIdleEUTRA : List SentResult := []
  measResultIdleNR : List SentResult := []
  deriving Repr, DecidableEq

/-- The idle measurement results of the response, when asked for and the stored
report concerns cells other than the PCell: each list of the variable goes to
its own field, restricted to valid results with their validity status when
validated ones are asked for. -/
@[req "REQ-38331-5.7.10.3-002" "REQ-38331-5.7.10.3-003" "REQ-38331-5.7.10.3-006"
  "REQ-38331-5.7.10.3-007"]
def idleResponse (q : Request) (concernsOtherCells : Bool) (validityDuration : Option Nat)
    (v : IdleReport) : IdleResponse :=
  if q.idleModeMeasurement && concernsOtherCells then
    { measResultIdleEUTRA :=
        validatedOnly q.validatedMeasurements validityDuration v.measReportIdleEUTRA,
      measResultIdleNR :=
        validatedOnly q.validatedMeasurements validityDuration v.measReportIdleNR }
  else {}

structure IdleVars where
  report : List IdleResult
  validityDuration : Option Nat
  deriving Repr, DecidableEq

/-- Delivery of a response that carried the results discards the report and
the validity duration. -/
@[req "REQ-38331-5.7.10.3-004" "REQ-38331-5.7.10.3-005" "REQ-38331-5.7.10.3-008"
  "REQ-38331-5.7.10.3-009"]
def idleAfterResponse (delivered carriedIdleResults : Bool) (v : IdleVars) : IdleVars :=
  if delivered && carriedIdleResults then ⟨[], none⟩ else v

/-- Reselection results, when asked for, restricted to the configured carriers
if a list is present, and to valid ones with their validity status when
asked. -/
@[req "REQ-38331-5.7.10.3-010" "REQ-38331-5.7.10.3-011" "REQ-38331-5.7.10.3-012"
  "REQ-38331-5.7.10.3-013"]
def reselectionResults (q : Request) (validityDuration : Option Nat)
    (carriers : Option (List Nat)) (rs : List IdleResult) : List SentResult :=
  if q.reselectionMeasurement then
    (validatedOnly q.validatedMeasurements validityDuration rs).filter fun r =>
      carriers.all (·.contains r.frequency)
  else []

theorem validated_results_carry_validity (d : Nat) (cs : Option (List Nat))
    (rs : List IdleResult) (q : Request) (h : q.validatedMeasurements = true) :
    ∀ r ∈ reselectionResults q (some d) cs rs, r.validityStatus = some d := by
  intro r hr
  unfold reselectionResults at hr
  split at hr
  · rw [h] at hr
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hr).1
    rfl
  · cases hr

/-! ### Logged measurements, sent in pieces -/

/-- The oldest entries that fit, and whether more remain. -/
def pieces {α : Type} (log : List α) (fits : Nat) : List α × Bool :=
  (log.take fits, !(log.drop fits).isEmpty)

/-- `VarLogMeasReport`. -/
structure LogVar (α : Type) where
  plmns : List Nat
  absoluteTimeInfo : Nat
  traceReference : Nat
  traceRecordingSessionRef : Nat
  tceId : Nat
  log : List α

/-- The logged measurements may go: asked for, the registered PLMN among the
stored ones, and entries to send. -/
def logDue {α : Type} (q : Request) (rplmn : Nat) (v : LogVar α) : Bool :=
  q.logMeasReport && v.plmns.contains rplmn && !v.log.isEmpty

/-- The logged entries of the response, from those logged first. -/
@[req "REQ-38331-5.7.10.3-018" "REQ-38331-5.7.10.3-019"]
def logEntries {α : Type} (q : Request) (rplmn : Nat) (v : LogVar α) (fits : Nat) :
    Option (List α × Bool) :=
  if logDue q rplmn v then some (pieces v.log fits) else none

structure LogReport (α : Type) where
  absoluteTimeStamp : Nat
  traceReference : Nat
  traceRecordingSessionRef : Nat
  tceId : Nat
  logMeasInfoList : List α
  logMeasAvailable : Bool

/-- A logged measurement report identifies the trace it belongs to. -/
@[req "REQ-38331-5.7.10.3-014" "REQ-38331-5.7.10.3-015" "REQ-38331-5.7.10.3-016"
  "REQ-38331-5.7.10.3-017"]
def logReport {α : Type} (q : Request) (rplmn : Nat) (v : LogVar α) (fits : Nat) :
    Option (LogReport α) :=
  (logEntries q rplmn v fits).map fun e =>
    { absoluteTimeStamp := v.absoluteTimeInfo, traceReference := v.traceReference,
      traceRecordingSessionRef := v.traceRecordingSessionRef, tceId := v.tceId,
      logMeasInfoList := e.1, logMeasAvailable := e.2 }

/-- The entries of the CSI log, when asked for. -/
@[req "REQ-38331-5.7.10.3-052" "REQ-38331-5.7.10.3-053"]
def csiLogEntries {α : Type} (q : Request) (log : List α) (fits : Nat) :
    Option (List α × Bool) :=
  if q.csiLogMeasReport && !log.isEmpty then some (pieces log fits) else none

/-- The entries kept after a confirmed delivery. -/
@[req "REQ-38331-5.7.10.3-055"]
def logAfterDelivery {α : Type} (delivered : Bool) (log : List α) (fits : Nat) : List α :=
  if delivered then log.drop fits else log

structure CsiLogConfig (α : Type) where
  id : Nat
  entries : List α

structure CsiLogCell (α : Type) where
  cell : Nat
  configs : List (CsiLogConfig α)

/-- The delivered CSI entries are discarded, then the configurations without
entries, then the cells without configurations. -/
@[req "REQ-38331-5.7.10.3-057"]
def csiAfterDelivery {α : Type} [BEq α] (delivered : Bool) (sent : List α)
    (cells : List (CsiLogCell α)) : List (CsiLogCell α) :=
  if !delivered then cells else
  (cells.map fun c => { c with
    configs := (c.configs.map fun k => { k with entries := k.entries.filter (!sent.contains ·) })
      |>.filter (!·.entries.isEmpty) }).filter (!·.configs.isEmpty)

theorem csi_no_empty_cell {α : Type} [BEq α] (sent : List α) (cells : List (CsiLogCell α)) :
    ∀ c ∈ csiAfterDelivery true sent cells, c.configs.isEmpty = false := by
  intro c hc
  simp only [csiAfterDelivery, Bool.not_true, Bool.false_eq_true, ite_false] at hc
  simpa using (List.mem_filter.1 hc).2

/-- Sent and kept entries make up the log, in order: nothing is lost or sent
twice. -/
theorem log_split {α : Type} (log : List α) (n : Nat) :
    (pieces log n).1 ++ logAfterDelivery true log n = log :=
  List.take_append_drop n log

theorem log_more_iff {α : Type} (log : List α) (n : Nat) :
    (pieces log n).2 = true ↔ n < log.length := by
  simp [pieces]

/-- The location information stored with a logged measurement entry. -/
structure LocationInfo where
  btLocationInfo : Bool := false
  wlanLocationInfo : Bool := false
  deriving Repr, DecidableEq

structure MoreLocation where
  logMeasAvailableBT : Bool := false
  logMeasAvailableWLAN : Bool := false
  deriving Repr, DecidableEq

/-- The kinds of location information that remain to be fetched: those of the
entries left out of the response. -/
@[req "REQ-38331-5.7.10.3-020" "REQ-38331-5.7.10.3-021"]
def remainingKinds (q : Request) (rplmn : Nat) (v : LogVar LocationInfo) (fits : Nat) :
    MoreLocation :=
  if logDue q rplmn v then
    { logMeasAvailableBT := (v.log.drop fits).any (·.btLocationInfo),
      logMeasAvailableWLAN := (v.log.drop fits).any (·.wlanLocationInfo) }
  else {}

/-! ### Random access, success reports, location and flight path -/

structure RaReportEntry where
  sdtFailedAt : Option Nat := none
  content : Nat := 0
  deriving Repr, DecidableEq

/-- The list goes as stored, with the time since a failed SDT, when asked for
and the registered PLMN is among the stored ones. -/
@[req "REQ-38331-5.7.10.3-022" "REQ-38331-5.7.10.3-023"]
def raReportResponse (q : Request) (rplmn now : Nat) (plmns : List Nat)
    (l : List RaReportEntry) : Option (List (Option Nat × Nat)) :=
  if q.raReport && plmns.contains rplmn && !l.isEmpty then
    some (l.map fun e => (e.sdtFailedAt.map (now - ·), e.content))
  else none

/-- The user plane interruption of a DAPS handover, once a PDCP PDU came from
the source and a new one from the target. -/
@[req "REQ-38331-5.7.10.3-044"]
def upInterruptionTime (q : Request) (daps : Bool) (lastSource firstNewTarget : Option Nat) :
    Option Nat :=
  if q.successHo && daps then
    lastSource.bind fun a => firstNewTarget.map (· - a)
  else none

/-- The successful handover report, when asked for, with the time since the
`MobilityFromNRCommand` it concerns. -/
@[req "REQ-38331-5.7.10.3-045" "REQ-38331-5.7.10.3-046"]
def successHoResponse (securityActivated : Bool) (q : Request) (rplmn now : Nat)
    (fromMobilityCommand : Bool) (s : Option Report) : Option (Option Nat × Nat) :=
  (included securityActivated q.successHo rplmn s).map fun r =>
    (if fromMobilityCommand then some (now - r.at_) else none, r.content)

@[req "REQ-38331-5.7.10.3-051"]
def flightPath {α : Type} (q : Request) (maxWaypoints : Nat) (path : Option (List α)) :
    Option (List α) :=
  if q.flightPathInfo then path.map (·.take maxWaypoints) else none

theorem flight_path_bounded {α : Type} (q : Request) (n : Nat) (p : Option (List α))
    (l : List α) (h : flightPath q n p = some l) : l.length ≤ n := by
  unfold flightPath at h
  split at h
  · cases p with
    | none => cases h
    | some x =>
      simp at h
      rw [← h]
      exact List.length_take_le _ _
  · cases h

/-! ### Mobility history -/

structure Visit where
  cell : Nat
  timeSpent : Nat
  scgActive : Option Nat := none
  deriving Repr, DecidableEq

/-- What the UE holds for the mobility history report. -/
structure PsHistory where
  /-- The UE supports PSCell mobility history information. -/
  supported : Bool := true
  /-- The UE is configured with a PSCell. -/
  configured : Bool := true
  /-- `visitedPSCellInfoList` is present in `VarMobilityHistoryReport`. -/
  listPresent : Bool := false
  deriving Repr, DecidableEq

/-- Asked for, the report has an entry for the current PCell before the stored
ones, the oldest going if the list is full. -/
@[req "REQ-38331-5.7.10.3-036" "REQ-38331-5.7.10.3-037"]
def addVisit (q : Request) (maxEntries cell entered now : Nat) (history : List Visit) :
    Option (List Visit) :=
  if q.mobilityHistory then
    some (({ cell, timeSpent := now - entered } :: history).take maxEntries)
  else none

theorem history_bounded (q : Request) (n c e t : Nat) (h l : List Visit)
    (k : addVisit q n c e t h = some l) : l.length ≤ n := by
  unfold addVisit at k
  split at k
  · cases k
    exact List.length_take_le _ _
  · cases k

/-- The current PSCell entry of a UE configured with one: time spent in it,
and the accumulated time its SCG was activated, from the activation spans of a
UE that records them. -/
@[req "REQ-38331-5.7.10.3-038" "REQ-38331-5.7.10.3-039" "REQ-38331-5.7.10.3-041"
  "REQ-38331-5.7.10.3-042"]
def psCellVisit (q : Request) (h : PsHistory) (cell entered now : Nat)
    (activeSpans : Option (List (Nat × Nat))) : Option Visit :=
  if q.mobilityHistory && h.supported && h.configured then
    some { cell, timeSpent := now - entered,
           scgActive := activeSpans.map fun l => (l.map fun x => x.2 - x.1).sum }
  else none

/-- Without a PSCell configured, the time without one: from its last release
when the stored list shows PSCells, else from the connection to the PCell. -/
@[req "REQ-38331-5.7.10.3-040" "REQ-38331-5.7.10.3-043"]
def withoutPsCell (q : Request) (h : PsHistory) (now connected : Nat)
    (lastRelease : Option Nat) : Option Nat :=
  if q.mobilityHistory && h.supported && !h.configured then
    some (now - (if h.listPresent then lastRelease.getD connected else connected))
  else none

/-! ### The bearer of the response -/

inductive Srb where
  | srb1
  | srb2
  | srb6
  deriving Repr, DecidableEq

/-- Logged measurements go on SRB2, CSI logs for the network's data
collection on SRB6, the rest on SRB1. -/
@[req "REQ-38331-5.7.10.3-054" "REQ-38331-5.7.10.3-056" "REQ-38331-5.7.10.3-058"]
def responseSrb (hasLogMeas hasCsiLog : Bool) : Srb :=
  if hasLogMeas then .srb2 else if hasCsiLog then .srb6 else .srb1

/-! ## The random access report (5.7.10.4) -/

inductive RaCell where
  | pCell
  | mcgSCell
  | scgSCell
  | psCell
  deriving Repr, DecidableEq

/-- The cell identity of an entry: global with the tracking area if available,
else the physical identity and carrier. -/
inductive RaCellId where
  | global (identity tac : Nat)
  | physical (pci carrier : Nat)
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.10.4-005" "REQ-38331-5.7.10.4-016"]
def cellIdentity (global : Option (Nat × Nat)) (pci carrier : Nat) : RaCellId :=
  match global with
  | some g => .global g.1 g.2
  | none => .physical pci carrier

/-- The `spCellId` that goes with the cell of the random access, if the UE
supports the indication. -/
@[req "REQ-38331-5.7.10.4-006" "REQ-38331-5.7.10.4-007" "REQ-38331-5.7.10.4-017"
  "REQ-38331-5.7.10.4-018"]
def spCellId (supported : Bool) (cell : RaCell) (pCell : Nat) (psCell : Option Nat)
    (cellIdIsGlobalPsCell : Bool) : Option Nat :=
  if !supported then none else
  match cell with
  | .pCell => none
  | .mcgSCell => some pCell
  | .scgSCell => some (psCell.getD pCell)
  | .psCell => if cellIdIsGlobalPsCell then none else some pCell

structure SdtFailure where
  failed : Bool
  cause : Option Nat
  deriving Repr, DecidableEq

/-- A failed SDT is marked; its cause is added by a UE that supports it. -/
@[req "REQ-38331-5.7.10.4-008" "REQ-38331-5.7.10.4-009" "REQ-38331-5.7.10.4-019"
  "REQ-38331-5.7.10.4-020"]
def sdtFailure (supported : Bool) (failureCause : Option Nat) : SdtFailure :=
  { failed := failureCause.isSome, cause := if supported then failureCause else none }

structure SdtEvaluation where
  dlRsrp : Option Int
  ulDataVolume : Option Nat
  deriving Repr, DecidableEq

/-- When MO-SDT was evaluated and its conditions were not met, the values of
the evaluation are reported. -/
@[req "REQ-38331-5.7.10.4-010" "REQ-38331-5.7.10.4-011" "REQ-38331-5.7.10.4-021"
  "REQ-38331-5.7.10.4-022"]
def sdtEvaluation (supported : Bool) (notMet : Option (Int × Nat)) : SdtEvaluation :=
  match supported, notMet with
  | true, some v => ⟨some v.1, some v.2⟩
  | _, _ => ⟨none, none⟩

/-- A finished random access procedure, as the report sees it. -/
structure RaProcedure (α : Type) where
  globalCellId : Option (Nat × Nat)
  pci : Nat
  carrier : Nat
  spCellSupported : Bool
  cell : RaCell
  pCell : Nat
  psCell : Option Nat
  purpose : Nat
  information : α
  sdtSupported : Bool
  sdtFailureCause : Option Nat
  sdtNotMet : Option (Int × Nat)

structure RaEntry (α : Type) where
  cellId : RaCellId
  spCellId : Option Nat
  raPurpose : Nat
  raInformationCommon : α
  sdt : SdtFailure × SdtEvaluation

/-- The content of a new entry, with the purpose of the procedure and the
information of 5.7.10.5. -/
def raEntry {α : Type} (p : RaProcedure α) : RaEntry α :=
  let cellId := cellIdentity p.globalCellId p.pci p.carrier
  let isGlobalPsCell := match cellId with
    | .global id _ => p.psCell = some id
    | .physical _ _ => false
  { cellId, spCellId := spCellId p.spCellSupported p.cell p.pCell p.psCell isGlobalPsCell,
    raPurpose := p.purpose, raInformationCommon := p.information,
    sdt := (sdtFailure p.sdtSupported p.sdtFailureCause,
      sdtEvaluation p.sdtSupported p.sdtNotMet) }

/-- `VarRA-Report`: the PLMN (or SNPN) identities and the entries. -/
structure RaVar (α : Type) where
  ids : List Nat := []
  entries : List (RaEntry α) := []

structure RaLimits where
  maxReports : Nat
  maxIds : Nat

/-- The variable is cleared when the current PLMN (or SNPN) is not one of
those it was collected in. -/
@[req "REQ-38331-5.7.10.4-002"]
def clearIfForeign {α : Type} (current : Nat) (v : RaVar α) : RaVar α :=
  if !v.entries.isEmpty && !v.ids.contains current then {} else v

/-- A new entry is appended while there is room for it, and for the identities
or the equivalent ones are all stored already. -/
@[req "REQ-38331-5.7.10.4-012" "REQ-38331-5.7.10.4-023"]
def newEntry {α : Type} (lim : RaLimits) (equivalents : List Nat) (p : RaProcedure α)
    (v : RaVar α) : Option (RaEntry α) :=
  if v.entries.length < lim.maxReports ∧
      (v.ids.length < lim.maxIds ∨ equivalents.all v.ids.contains) then
    some (raEntry p)
  else none

/-- The report after a procedure: cleared if it comes from elsewhere, then the
new entry is appended if there is room, with the equivalent PLMNs or SNPNs
when the UE has stored some, else the selected one. -/
@[req "REQ-38331-5.7.10.4-003" "REQ-38331-5.7.10.4-004" "REQ-38331-5.7.10.4-014"
  "REQ-38331-5.7.10.4-015"]
def record {α : Type} (lim : RaLimits) (current : Nat) (equivalents : List Nat)
    (p : RaProcedure α) (v : RaVar α) : RaVar α :=
  let v := clearIfForeign current v
  match newEntry lim equivalents p v with
  | some e =>
    { ids := (if equivalents.isEmpty then [current] else equivalents).take lim.maxIds,
      entries := v.entries ++ [e] }
  | none => v

/-- The report never outgrows its limit. -/
theorem record_bounded {α : Type} (lim : RaLimits) (c : Nat) (eq : List Nat)
    (p : RaProcedure α) (v : RaVar α) (h : v.entries.length ≤ lim.maxReports) :
    (record lim c eq p v).entries.length ≤ lim.maxReports := by
  have hc : (clearIfForeign c v).entries.length ≤ lim.maxReports := by
    unfold clearIfForeign
    split
    · simp
    · exact h
  unfold record newEntry
  simp only
  split
  · rename_i heq
    split at heq
    · rename_i hh
      simp
      omega
    · cases heq
  · exact hc

/-- The information may be discarded 48 hours after the last entry. -/
@[req "REQ-38331-5.7.10.4-025" "REQ-38331-5.7.10.6-013"]
def mayDiscard (hoursSinceLastEntry : Nat) : Bool := 48 ≤ hoursSinceLastEntry

/-- The PSCell report may also be discarded on deregistration. -/
@[req "REQ-38331-5.7.10.7-029"]
def mayDiscardPsCellReport (hoursSinceLastEntry : Nat) (deregistered : Bool) : Bool :=
  mayDiscard hoursSinceLastEntry || deregistered

/-! ## The random access information (5.7.10.5) -/

structure UlBwp where
  id : Nat
  locationAndBandwidth : Nat
  subcarrierSpacing : Nat
  deriving Repr, DecidableEq

structure FrequencyInfo where
  absoluteFrequencyPointA : Nat
  locationAndBandwidth : Nat
  subcarrierSpacing : Nat
  /-- `msgA-RO-FrequencyStart` and `msgA-RO-FDM`. -/
  msgARo : Option (Nat × Nat)
  msgAScs : Option Nat
  deriving Repr, DecidableEq

/-- The frequency description of the resources of the UL BWP used; the 2-step
ones are given for contention based resources that were used. -/
@[req "REQ-38331-5.7.10.5-002" "REQ-38331-5.7.10.5-003" "REQ-38331-5.7.10.5-004"]
def frequencyInfo (pointA : Nat) (bwps : List UlBwp) (used : Nat) (contentionBased : Bool)
    (msgARo : Option (Nat × Nat)) (msgAScs : Option Nat) : Option FrequencyInfo :=
  (bwps.find? (·.id == used)).map fun b =>
    ⟨pointA, b.locationAndBandwidth, b.subcarrierSpacing,
      if contentionBased then msgARo else none, if contentionBased then msgAScs else none⟩

inductive MsgASpacing where
  | msgA (scs : Nat)
  | msgAFromPrachIndex (scs : Nat)
  | msg1 (scs : Nat)
  deriving Repr, DecidableEq

/-- The 2-step subcarrier spacing as configured, else derived from the PRACH
configuration index when only 2-step resources are in the BWP, else that of the
4-step resources. -/
def spacingChoice (configured : Option Nat) (onlyTwoStep : Bool) (fromIndex msg1 : Nat) :
    MsgASpacing :=
  match configured with
  | some v => .msgA v
  | none => if onlyTwoStep then .msgAFromPrachIndex fromIndex else .msg1 msg1

/-- The spacing given with contention based resources. -/
@[req "REQ-38331-5.7.10.5-005" "REQ-38331-5.7.10.5-006" "REQ-38331-5.7.10.5-007"]
def msgASpacing (contentionBased : Bool) (configured : Option Nat) (onlyTwoStep : Bool)
    (fromIndex msg1 : Nat) : Option MsgASpacing :=
  if contentionBased then some (spacingChoice configured onlyTwoStep fromIndex msg1) else none

/-- The same spacing is given with the contention free resources. -/
@[req "REQ-38331-5.7.10.5-017" "REQ-38331-5.7.10.5-018" "REQ-38331-5.7.10.5-019"]
def cfraMsgASpacing (contentionFree : Bool) (configured : Option Nat) (onlyTwoStep : Bool)
    (fromIndex msg1 : Nat) : Option MsgASpacing :=
  if contentionFree then some (spacingChoice configured onlyTwoStep fromIndex msg1) else none

inductive Msg1Spacing where
  | msg1 (scs : Nat)
  | msg1FromPrachIndex (scs : Nat)
  deriving Repr, DecidableEq

/-- With contention based resources, the 4-step subcarrier spacing when
configured and different from the 2-step one; otherwise the one derived from
the PRACH configuration index, unless the 2-step report already derived the
same. -/
@[req "REQ-38331-5.7.10.5-010" "REQ-38331-5.7.10.5-011"]
def msg1Spacing (contentionBased : Bool) (configured : Option Nat) (fromIndex : Nat)
    (msgAScs msgAFromIndex : Option Nat) : Option Msg1Spacing :=
  if !contentionBased then none else
  let derived := if msgAFromIndex = some fromIndex then none
    else some (.msg1FromPrachIndex fromIndex)
  match configured with
  | some v => if msgAScs = some v then derived else some (.msg1 v)
  | none => derived

/-- The same for the contention free resources, without the comparison. -/
@[req "REQ-38331-5.7.10.5-013" "REQ-38331-5.7.10.5-014"]
def cfraMsg1Spacing (contentionFree : Bool) (configured : Option Nat) (fromIndex : Nat) :
    Option Msg1Spacing :=
  if contentionFree then
    some (match configured with
      | some v => .msg1 v
      | none => .msg1FromPrachIndex fromIndex)
  else none

/-- With contention based resources, a 4-step frequency start or FDM value is
given only when it differs from the 2-step one. -/
def differingValue (contentionBased : Bool) (msg1 msgA : Option Nat) : Option Nat :=
  if !contentionBased || msg1 = msgA then none else msg1

structure MsgAPusch where
  mcs : Option Nat
  nrofPrbs : Option Nat
  timeDomainAllocation : Option Nat
  frequencyStart : Option Nat
  nrofFdm : Option Nat
  deriving Repr, DecidableEq

structure CfraResources where
  /-- `msg1-FrequencyStartCFRA` and `msg1-FDMCFRA`. -/
  msg1 : Option (Nat × Nat)
  /-- `msgA-RO-FrequencyStartCFRA` and `msgA-RO-FDMCFRA`. -/
  msgARo : Option (Nat × Nat)
  /-- The MCS and PUSCH occasion parameters of msgA. -/
  msgAPusch : Option MsgAPusch
  deriving Repr, DecidableEq

/-- The contention free resources are described when they were used. -/
@[req "REQ-38331-5.7.10.5-012" "REQ-38331-5.7.10.5-015" "REQ-38331-5.7.10.5-016"]
def cfraResources (contentionFree : Bool) (msg1 msgARo : Option (Nat × Nat))
    (msgAPusch : Option MsgAPusch) : CfraResources :=
  if contentionFree then ⟨msg1, msgARo, msgAPusch⟩ else ⟨none, none, none⟩

structure TwoStepFields where
  dlPathlossRsrp : Int
  msgATransMax : Option Nat
  msgAPuschPayloadSize : Nat
  deriving Repr, DecidableEq

/-- The fields of a 2-step procedure. `msgA-TransMax` is the dedicated value
for a reconfiguration with sync or an LTM switch, else the common one. -/
@[req "REQ-38331-5.7.10.5-020" "REQ-38331-5.7.10.5-021" "REQ-38331-5.7.10.5-022"
  "REQ-38331-5.7.10.5-023"]
def twoStepFields (twoStep : Bool) (pathlossRsrp : Int) (syncOrLtm : Bool)
    (dedicated common : Option Nat) (payload : Nat) : Option TwoStepFields :=
  if twoStep then
    some ⟨pathlossRsrp, if syncOrLtm && dedicated.isSome then dedicated else common, payload⟩
  else none

structure OnDemandSi where
  intendedSibs : List Nat
  ssbsForSiAcquisition : List Nat
  onDemandSiSuccess : Option Unit
  deriving Repr, DecidableEq

/-- The fields of a random access that requested on-demand system
information. -/
@[req "REQ-38331-5.7.10.5-024" "REQ-38331-5.7.10.5-025" "REQ-38331-5.7.10.5-026"]
def onDemandSi (siRequest success : Bool) (sibs ssbs : List Nat) : Option OnDemandSi :=
  if siRequest then some ⟨sibs, ssbs, if success then some () else none⟩ else none

/-- The preamble partition of a feature combination. -/
structure Partition where
  startPreambleForThisPartition : Nat
  numberOfPreamblesPerSsbForThisPartition : Nat
  deriving Repr, DecidableEq

/-- Both values are those of the last used `FeatureCombinationPreambles`. -/
@[req "REQ-38331-5.7.10.5-027" "REQ-38331-5.7.10.5-028"]
def partitionFields (used : List Partition) : Option Partition := used.getLast?

structure Attempt where
  /-- SS/PBCH block (or CSI-RS) used. -/
  beam : Nat
  lbtFailed : Bool := false
  contentionDetected : Option Bool := none
  fallback : Bool := false
  aboveThreshold : Option Bool := none
  deriving Repr, DecidableEq

structure PerBeam where
  beam : Nat
  sent : Nat
  allBlocked : Bool
  attempts : List Attempt
  deriving Repr, DecidableEq

/-- Group successive attempts on the same beam. -/
def group : List Attempt → List (List Attempt)
  | [] => []
  | a :: rest =>
    match group rest with
    | (b :: g) :: gs => if a.beam = b.beam then (a :: b :: g) :: gs else [a] :: (b :: g) :: gs
    | other => [a] :: other

theorem group_flatten (l : List Attempt) : (group l).flatten = l := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    unfold group
    split
    · rename_i b g gs heq
      rw [heq] at ih
      split <;> simp [← ih]
    · simp [ih]

inductive RsKind where
  | ssb
  | csiRs
  deriving Repr, DecidableEq

structure PerRs where
  rs : RsKind
  index : Nat
  sent : Nat
  allBlocked : Bool
  lbtDetected : Bool
  attempts : List Attempt
  deriving Repr, DecidableEq

/-- The successive attempts on one reference signal: how many, whether LBT
blocked all of them or only the last, and those not blocked, in order. -/
def perRs (rs : RsKind) (g : List Attempt) : PerRs :=
  { rs, index := (g.head?.map (·.beam)).getD 0, sent := g.length,
    allBlocked := g.all (·.lbtFailed),
    lbtDetected := !g.all (·.lbtFailed) && (g.getLast?.any (·.lbtFailed)),
    attempts := g.filter (!·.lbtFailed) }

@[req "REQ-38331-5.7.10.5-029" "REQ-38331-5.7.10.5-030" "REQ-38331-5.7.10.5-031"
  "REQ-38331-5.7.10.5-032"]
def perBeam (g : List Attempt) : PerRs := perRs .ssb g

@[req "REQ-38331-5.7.10.5-038" "REQ-38331-5.7.10.5-039" "REQ-38331-5.7.10.5-040"
  "REQ-38331-5.7.10.5-041"]
def perCsiRs (g : List Attempt) : PerRs := perRs .csiRs g

/-- The report counts every attempt exactly once. -/
theorem attempts_counted (l : List Attempt) :
    (((group l).map perBeam).map (·.sent)).sum = l.length := by
  conv => rhs; rw [← group_flatten l]
  rw [List.length_flatten, List.map_map]
  rfl

structure ContentionFields where
  contentionDetected : Option Bool
  fallbackToFourStepRA : Bool
  deriving Repr, DecidableEq

/-- Whether contention was detected is told for contention based attempts that
did not request other system information; a fallback of a 2-step attempt is
flagged. -/
@[req "REQ-38331-5.7.10.5-033" "REQ-38331-5.7.10.5-034" "REQ-38331-5.7.10.5-035"]
def contentionFields (contentionBased otherSi resolved twoStep fellBack : Bool) :
    ContentionFields :=
  ⟨if contentionBased && !otherSi then some (!resolved) else none, twoStep && fellBack⟩

/-- For a contention based attempt, or a contention free one ordered by PDCCH,
whether the SS/PBCH block was above the threshold of its access type. -/
@[req "REQ-38331-5.7.10.5-036" "REQ-38331-5.7.10.5-037"]
def dlRsrpAboveThreshold (contentionBased pdcchOrder twoStep : Bool)
    (rsrp threshold msgAThreshold : Int) : Option Bool :=
  if contentionBased || pdcchOrder then
    some (decide ((if twoStep then msgAThreshold else threshold) < rsrp))
  else none

/-- The number of attempts that LBT failed, if there was any. -/
@[req "REQ-38331-5.7.10.5-042"]
def lbtFailureCount (l : List Attempt) : Option Nat :=
  let n := (l.filter (·.lbtFailed)).length
  if n = 0 then none else some n

structure UplinkBwp where
  locationAndBandwidth : Nat
  subcarrierSpacing : Nat
  /-- Consistent LBT failure triggered on it and not cancelled. -/
  lbtFailed : Bool := false
  deriving Repr, DecidableEq

/-- The BWPs with a consistent LBT failure, in the order they were selected. -/
@[req "REQ-38331-5.7.10.5-043" "REQ-38331-5.7.10.5-044"]
def attemptedBwps (selected : List UplinkBwp) : List (Nat × Nat) :=
  (selected.filter (·.lbtFailed)).map fun b => (b.locationAndBandwidth, b.subcarrierSpacing)

/-! ## Successful handover report (5.7.10.6) -/

/-- A timer ran for more than `pct` percent of its value. -/
def overThreshold (elapsed configured pct : Nat) : Bool := pct * configured < elapsed * 100

theorem over_threshold_monotone (e e' c p : Nat) (h : e ≤ e') (ho : overThreshold e c p = true) :
    overThreshold e' c p = true := by
  simp [overThreshold] at *
  omega

structure ShrReport where
  causes : List SuccessHoContent.Cause
  content : Nat
  deriving Repr, DecidableEq

/-- When a triggering condition of the report holds, the new report replaces
the stored one. -/
@[req "REQ-38331-5.7.10.6-002"]
def newShrReport (stored : Option ShrReport) (t : SuccessHoContent.Timing) (content : Nat) :
    Option ShrReport :=
  if (SuccessHoContent.causes t).isEmpty then stored
  else some ⟨SuccessHoContent.causes t, content⟩

theorem ordinary_handover_not_stored (s : Option ShrReport) (c : Nat) :
    newShrReport s {} c = s := rfl

/-- A cell with its measurements. -/
structure MeasuredCell where
  identity : Option (Nat ⊕ (Nat × Nat))
  cellResults : List Int
  rsIndexResults : List (Nat × Int)
  deriving Repr, DecidableEq

/-- `rlf-InSourceDAPS`: the last handover was a DAPS one and the source PCell
failed during it while T304 ran. -/
@[req "REQ-38331-5.7.10.6-007"]
def rlfInSourceDaps (lastWasDaps sourceRlfWhileT304 : Bool) : Bool :=
  lastWasDaps && sourceRlfWhileT304

structure SourcePCellInfo where
  /-- Global cell identity and tracking area code. -/
  sourcePCellId : Option (Nat × Nat)
  cellResults : List Int
  rsIndexResults : List (Nat × Int)
  /-- `resultsSSB-Indexes` of `sourceCellMeasL1`. -/
  l1Results : Option (List (Nat × Int))
  rlfInSourceDaps : Bool
  deriving Repr, DecidableEq

/-- The source PCell, with its L1 results when the UE supports the report for
MCG LTM, was configured with it there and has results. -/
@[req "REQ-38331-5.7.10.6-003" "REQ-38331-5.7.10.6-004" "REQ-38331-5.7.10.6-005"
  "REQ-38331-5.7.10.6-006"]
def sourcePCellInfo (globalId : Option (Nat × Nat)) (cellResults : List Int)
    (rsIndexResults : List (Nat × Int)) (ltmSupported ltmConfigured : Bool)
    (l1 : List (Nat × Int)) (lastWasDaps sourceRlfWhileT304 : Bool) : SourcePCellInfo :=
  ⟨globalId, cellResults, rsIndexResults,
    if ltmSupported && ltmConfigured && !l1.isEmpty then some l1 else none,
    rlfInSourceDaps lastWasDaps sourceRlfWhileT304⟩

structure ChoScgCells where
  sourcePsCellId : Option (Nat × Nat)
  cellResults : List Int
  rsIndexResults : List (Nat × Int)
  targetPsCellId : Nat ⊕ (Nat × Nat)
  deriving Repr, DecidableEq

/-- After a CHO with candidate SCGs: the source PSCell with its measurements,
and the target PSCell. -/
@[req "REQ-38331-5.7.10.6-008" "REQ-38331-5.7.10.6-009" "REQ-38331-5.7.10.6-010"]
def choScgCells (choWithScg : Bool) (sourceGlobalId : Option (Nat × Nat))
    (cellResults : List Int) (rsIndexResults : List (Nat × Int)) (targetGlobalId : Option Nat)
    (pci arfcn : Nat) : Option ChoScgCells :=
  if choWithScg then
    some ⟨sourceGlobalId, cellResults, rsIndexResults,
      SuccessHoContent.cellIdentity targetGlobalId pci arfcn⟩
  else none

/-! ## Successful PSCell change or addition report (5.7.10.7) -/

structure PsTiming where
  t304Ratio : Nat := 0
  t304Threshold : Option Nat := none
  /-- `sn-InitiatedPSCellChange` is configured. -/
  snInitiated : Bool := false
  t310Ratio : Nat := 0
  /-- `thresholdPercentageT310-SCG` as configured by the source PSCell, and by
  the PCell. -/
  t310ByPsCell : Option Nat := none
  t310ByPCell : Option Nat := none
  t312Running : Bool := false
  t312Ratio : Nat := 0
  t312ByPsCell : Option Nat := none
  t312ByPCell : Option Nat := none
  deriving Repr, DecidableEq

inductive SprCause where
  | t304
  | t310
  | t312
  deriving Repr, DecidableEq

/-- The thresholds of T310 and T312 are those of the node that initiated the
change. -/
@[req "REQ-38331-5.7.10.7-014" "REQ-38331-5.7.10.7-016" "REQ-38331-5.7.10.7-017"]
def sprCauses (t : PsTiming) : List SprCause :=
  (if SuccessHoContent.over t.t304Ratio t.t304Threshold then [.t304] else [])
    ++ (if SuccessHoContent.over t.t310Ratio
          (if t.snInitiated then t.t310ByPsCell else t.t310ByPCell) then [.t310] else [])
    ++ (if t.t312Running && SuccessHoContent.over t.t312Ratio
          (if t.snInitiated then t.t312ByPsCell else t.t312ByPCell) then [.t312] else [])

structure SprReport where
  causes : List SprCause
  content : Nat
  deriving Repr, DecidableEq

/-- When a triggering condition holds, the new report replaces the stored
one. -/
@[req "REQ-38331-5.7.10.7-002"]
def newSprReport (stored : Option SprReport) (t : PsTiming) (content : Nat) : Option SprReport :=
  if (sprCauses t).isEmpty then stored else some ⟨sprCauses t, content⟩

/-- The random access of a slow change is reported with it. -/
def sprRaInformation {α : Type} (t : PsTiming) (common : α) : Option α :=
  if (sprCauses t).contains .t304 then some common else none

structure PCellInfo where
  pCellId : Nat
  targetPCellId : Option (Nat ⊕ (Nat × Nat))
  cRnti : Option Nat
  deriving Repr, DecidableEq

/-- After a CHO with candidate SCGs, the source and target PCells and the new
C-RNTI; else the PCell. -/
@[req "REQ-38331-5.7.10.7-005"]
def pCellInfo (choWithScg : Bool) (sourcePCell pCell : Nat) (targetGlobalId : Option Nat)
    (pci arfcn cRnti : Nat) : PCellInfo :=
  if choWithScg then
    ⟨sourcePCell, some (SuccessHoContent.cellIdentity targetGlobalId pci arfcn), some cRnti⟩
  else ⟨pCell, none, none⟩

/-- A cell identified globally if known, else by PCI and carrier, with its
measurements. -/
def measuredCell (globalId : Option Nat) (pci arfcn : Nat) (cellResults : List Int)
    (rsIndexResults : List (Nat × Int)) : MeasuredCell :=
  ⟨some (SuccessHoContent.cellIdentity globalId pci arfcn), cellResults, rsIndexResults⟩

/-- The source PSCell is reported for a PSCell change. -/
@[req "REQ-38331-5.7.10.7-008" "REQ-38331-5.7.10.7-009"]
def sourcePsInfo (change : Bool) (globalId : Option Nat) (pci arfcn : Nat)
    (cellResults : List Int) (rsIndexResults : List (Nat × Int)) : Option MeasuredCell :=
  if change then some (measuredCell globalId pci arfcn cellResults rsIndexResults) else none

structure TargetPsInfo where
  cell : MeasuredCell
  timeSinceCpacReconfig : Option Nat
  deriving Repr, DecidableEq

/-- The target PSCell; for a conditional change also the time from the start of
its execution to the reception of the configuration. -/
@[req "REQ-38331-5.7.10.7-011" "REQ-38331-5.7.10.7-012" "REQ-38331-5.7.10.7-013"]
def targetPsInfo (globalId : Option Nat) (pci arfcn : Nat) (cellResults : List Int)
    (rsIndexResults : List (Nat × Int)) (conditional : Bool) (received executionStart : Nat) :
    TargetPsInfo :=
  ⟨measuredCell globalId pci arfcn cellResults rsIndexResults,
    if conditional then some (executionStart - received) else none⟩

/-- The measurement objects considered are those of the node that initiated
the change. -/
@[req "REQ-38331-5.7.10.7-018" "REQ-38331-5.7.10.7-019"]
def consideredObjects (snInitiated : Bool) (sourcePsCell pCell : List Nat) : List Nat :=
  if snInitiated then sourcePsCell else pCell

/-- With an SN initiated change, the location information follows the source
PSCell's configuration and the flag is included; else the PCell's. -/
@[req "REQ-38331-5.7.10.7-027"]
def locationAndInitiator {α : Type} (snInitiated : Bool) (sourcePsCellLocation pCellLocation : α) :
    α × Bool :=
  if snInitiated then (sourcePsCellLocation, true) else (pCellLocation, false)

/-- What was configured for the successful PSCell change report. -/
structure SprConfig where
  sourceSuccessPsConfig : Bool
  targetT304ScgThreshold : Option Nat
  deriving Repr, DecidableEq

/-- After the report is stored, both are released. -/
@[req "REQ-38331-5.7.10.7-028"]
def releaseSprConfig (c : SprConfig) : SprConfig :=
  { c with sourceSuccessPsConfig := false, targetT304ScgThreshold := none }

/-! ## The fields of the response and of the reports, by name -/

/-- The reports of a `UEInformationResponse`, under the names of its fields. -/
structure ReportFields where
  rlfReport : Option Nat := none
  successPSCellReport : Option Nat := none
  deriving Repr, DecidableEq

/-- Each report asked for and stored under the registered PLMN goes, after
security activation, into its own field. -/
@[req "REQ-38331-5.7.10.3-026" "REQ-38331-5.7.10.3-048"]
def reportFields (securityActivated rlfReportReq successPSCellReportReq : Bool) (rplmn : Nat)
    (v : Reports) : ReportFields :=
  { rlfReport := (included securityActivated rlfReportReq rplmn v.rlf).map (·.content),
    successPSCellReport :=
      (included securityActivated successPSCellReportReq rplmn v.successPsCell).map (·.content) }

/-- `VarConnEstFailReport` and `VarConnEstFailReportList`. -/
structure CefVars where
  report : Option Report := none
  list : List Report := []
  deriving Repr, DecidableEq

structure CefEntry where
  timeSinceFailure : Nat
  content : Nat
  deriving Repr, DecidableEq

structure CefResponse where
  connEstFailReport : Option CefEntry := none
  connEstFailReportList : List CefEntry := []
  deriving Repr, DecidableEq

/-- Asked for, and the registered PLMN is that of the stored report or of one
entry of the list: the report goes with the time since its failure, and a UE
that supports multiple reports adds each entry of the list, with its own. -/
@[req "REQ-38331-5.7.10.3-033" "REQ-38331-5.7.10.3-034"]
def connEstFailFields (securityActivated requested multipleCefSupported : Bool) (rplmn now : Nat)
    (v : CefVars) : CefResponse :=
  if securityActivated && requested &&
      (v.report.any (·.plmns.contains rplmn) || v.list.any (·.plmns.contains rplmn)) then
    { connEstFailReport := v.report.map fun r => ⟨now - r.at_, r.content⟩,
      connEstFailReportList :=
        if multipleCefSupported then v.list.map fun r => ⟨now - r.at_, r.content⟩ else [] }
  else {}

/-- A confirmed delivery of the response discards the report and the list. -/
@[req "REQ-38331-5.7.10.3-035"]
def cefAfterDelivery (delivered carried : Bool) (v : CefVars) : CefVars :=
  if delivered && carried then { report := none, list := [] } else v

structure Msg1Ro where
  msg1FrequencyStart : Option Nat
  msg1Fdm : Option Nat
  deriving Repr, DecidableEq

/-- The 4-step frequency start and FDM, each compared with the 2-step one. -/
@[req "REQ-38331-5.7.10.5-008" "REQ-38331-5.7.10.5-009"]
def msg1Ro (contentionBased : Bool) (msg1FrequencyStart msg1Fdm : Option Nat)
    (msgARo : Option (Nat × Nat)) : Msg1Ro :=
  { msg1FrequencyStart := differingValue contentionBased msg1FrequencyStart (msgARo.map (·.1)),
    msg1Fdm := differingValue contentionBased msg1Fdm (msgARo.map (·.2)) }

/-- What clause 5.7.10.5 reads from a finished random access procedure. -/
structure RaFacts where
  pointA : Nat
  bwps : List UlBwp
  usedBwp : Nat
  contentionBased : Bool := false
  contentionFree : Bool := false
  msgARo : Option (Nat × Nat) := none
  msgAScs : Option Nat := none
  onlyTwoStep : Bool := false
  msgAFromIndex : Nat := 0
  msg1Scs : Nat := 0
  msg1FrequencyStart : Option Nat := none
  msg1Fdm : Option Nat := none
  msg1ScsConfigured : Option Nat := none
  msg1FromIndex : Nat := 0
  cfraMsg1 : Option (Nat × Nat) := none
  cfraMsgARo : Option (Nat × Nat) := none
  msgAPusch : Option MsgAPusch := none
  twoStep : Bool := false
  pathlossRsrp : Int := 0
  syncOrLtm : Bool := false
  dedicatedTransMax : Option Nat := none
  commonTransMax : Option Nat := none
  payload : Nat := 0
  siRequest : Bool := false
  siSuccess : Bool := false
  sibs : List Nat := []
  ssbs : List Nat := []
  partitions : List Partition := []
  /-- The successive attempts on each reference signal, in order. -/
  runs : List (RsKind × List Attempt) := []
  selectedBwps : List UplinkBwp := []

/-- `ra-InformationCommon`. -/
structure RaInformationCommon where
  frequency : Option FrequencyInfo
  msgASpacing : Option MsgASpacing
  msg1Ro : Msg1Ro
  msg1Spacing : Option Msg1Spacing
  cfra : CfraResources
  cfraMsg1Spacing : Option Msg1Spacing
  cfraMsgASpacing : Option MsgASpacing
  twoStep : Option TwoStepFields
  onDemandSi : Option OnDemandSi
  partition : Option Partition
  perRAInfoList : List PerRs
  numberOfLbtFailures : Option Nat
  attemptedBwpInfoList : List (Nat × Nat)

/-- The content of `ra-InformationCommon` as clause 5.7.10.5 determines it. -/
def raInformationCommon (f : RaFacts) : RaInformationCommon :=
  let msgAFromIndex := match msgASpacing f.contentionBased f.msgAScs f.onlyTwoStep
      f.msgAFromIndex f.msg1Scs with
    | some (.msgAFromPrachIndex _) => some f.msgAFromIndex
    | _ => none
  { frequency := frequencyInfo f.pointA f.bwps f.usedBwp f.contentionBased f.msgARo f.msgAScs,
    msgASpacing :=
      msgASpacing f.contentionBased f.msgAScs f.onlyTwoStep f.msgAFromIndex f.msg1Scs,
    msg1Ro := msg1Ro f.contentionBased f.msg1FrequencyStart f.msg1Fdm f.msgARo,
    msg1Spacing := msg1Spacing f.contentionBased f.msg1ScsConfigured f.msg1FromIndex f.msgAScs
      msgAFromIndex,
    cfra := cfraResources f.contentionFree f.cfraMsg1 f.cfraMsgARo f.msgAPusch,
    cfraMsg1Spacing := cfraMsg1Spacing f.contentionFree f.msg1ScsConfigured f.msg1FromIndex,
    cfraMsgASpacing :=
      cfraMsgASpacing f.contentionFree f.msgAScs f.onlyTwoStep f.msgAFromIndex f.msg1Scs,
    twoStep := twoStepFields f.twoStep f.pathlossRsrp f.syncOrLtm f.dedicatedTransMax
      f.commonTransMax f.payload,
    onDemandSi := onDemandSi f.siRequest f.siSuccess f.sibs f.ssbs,
    partition := partitionFields f.partitions,
    perRAInfoList := f.runs.map fun r =>
      match r.1 with
      | .ssb => perBeam r.2
      | .csiRs => perCsiRs r.2,
    numberOfLbtFailures := lbtFailureCount (f.runs.flatMap (·.2)),
    attemptedBwpInfoList := attemptedBwps f.selectedBwps }

/-- The new entry of `VarRA-Report` carries the information of clause 5.7.10.5
built from the procedure. -/
@[req "REQ-38331-5.7.10.4-013" "REQ-38331-5.7.10.4-024"]
def newEntryOfProcedure (lim : RaLimits) (equivalents : List Nat) (p : RaProcedure RaFacts)
    (v : RaVar RaInformationCommon) : Option (RaEntry RaInformationCommon) :=
  newEntry lim equivalents { p with information := raInformationCommon p.information } v

/-- The PSCell report of a change over the T304 threshold carries the
information of clause 5.7.10.5 of the random access in the target PSCell. -/
@[req "REQ-38331-5.7.10.7-015"]
def sprRaInformationCommon (t : PsTiming) (target : RaFacts) : Option RaInformationCommon :=
  sprRaInformation t (raInformationCommon target)

/-- After a CHO with candidate SCGs, the target PSCell with its tracking area
code if the global identity is available. -/
@[req "REQ-38331-5.7.10.6-011"]
def choTargetPsCellId (choWithScg : Bool) (global : Option (Nat × Nat)) (pci arfcn : Nat) :
    Option RaCellId :=
  if choWithScg then some (cellIdentity global pci arfcn) else none

/-- The PCell identities of the PSCell report. -/
structure PCellIds where
  /-- Global cell identity, and the tracking area code if available. -/
  pCellId : Nat × Option Nat
  targetPCellId : Option RaCellId
  deriving Repr, DecidableEq

/-- After a CHO with candidate SCGs, the source and target PCells; else the
PCell. -/
@[req "REQ-38331-5.7.10.7-003" "REQ-38331-5.7.10.7-004" "REQ-38331-5.7.10.7-006"]
def pCellIds (choWithScg : Bool) (sourcePCell pCell : Nat × Option Nat)
    (targetGlobal : Option (Nat × Nat)) (pci arfcn : Nat) : PCellIds :=
  if choWithScg then
    { pCellId := sourcePCell, targetPCellId := some (cellIdentity targetGlobal pci arfcn) }
  else { pCellId := pCell, targetPCellId := none }

/-- The source PSCell of a PSCell change, by global identity and tracking area
code, else by physical identity and carrier. -/
@[req "REQ-38331-5.7.10.7-007"]
def sourcePsCellId (change : Bool) (global : Option (Nat × Nat)) (pci arfcn : Nat) :
    Option RaCellId :=
  if change then some (cellIdentity global pci arfcn) else none

/-- The target PSCell, identified the same way. -/
@[req "REQ-38331-5.7.10.7-010"]
def targetPsCellId (global : Option (Nat × Nat)) (pci arfcn : Nat) : RaCellId :=
  cellIdentity global pci arfcn

/-! ## Examples -/

#guard responseSrb false true = .srb6
#guard (pieces [1, 2, 3] 2) = ([1, 2], true)
#guard ((group [⟨1, false, none, false, none⟩, ⟨1, true, none, false, none⟩,
  ⟨2, false, none, false, none⟩]).map fun g => (perBeam g).sent) = [2, 1]
#guard overThreshold 81 100 80 = true
#guard (connEstFailFields true true true 1 10
  { list := [{ at_ := 4, plmns := [1], content := 7 }] }).connEstFailReportList = [⟨6, 7⟩]
#guard (msg1Ro true (some 5) (some 2) (some (5, 3))) = ⟨none, some 2⟩

end FiveGLean.TS38331.UeInfo
