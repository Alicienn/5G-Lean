/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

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
among the stored ones. -/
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

/-- A requested report of the registered PLMN is copied as stored. -/
@[req "REQ-38331-5.7.10.3-026" "REQ-38331-5.7.10.3-033" "REQ-38331-5.7.10.3-048"]
theorem included_as_stored (p : Nat) (r : Report) (h : p ∈ r.plmns) :
    included true true p (some r) = some r := by
  simp [included, Option.filter, h]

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
@[req "REQ-38331-5.7.10.3-024" "REQ-38331-5.7.10.3-027" "REQ-38331-5.7.10.3-031"
  "REQ-38331-5.7.10.3-035"]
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

/-- `timeSinceFailure` and the like: the time elapsed since the event. -/
@[req "REQ-38331-5.7.10.3-025" "REQ-38331-5.7.10.3-028" "REQ-38331-5.7.10.3-032"
  "REQ-38331-5.7.10.3-034"]
def timeSince (now : Nat) (r : Report) : Nat := now - r.at_

inductive RlfContent where
  | nr (report : Report)
  | eutra (failedPCellIdEutra : Nat) (measResult : Report)
  deriving Repr, DecidableEq

/-- The NR radio link failure report has priority; else the E-UTRA one, by a
UE that can report across RATs, with the PCell of that failure. -/
@[req "REQ-38331-5.7.10.3-029" "REQ-38331-5.7.10.3-030"]
def rlfContent (crossRat : Bool) (nr : Option Report) (eutra : Option (Nat × Report)) :
    Option RlfContent :=
  match nr with
  | some r => some (.nr r)
  | none => if crossRat then eutra.map fun e => .eutra e.1 e.2 else none

/-! ### Idle and reselection measurements -/

structure IdleResult where
  frequency : Nat
  stillValid : Bool
  deriving Repr, DecidableEq

structure SentResult where
  frequency : Nat
  validityStatus : Option Nat
  deriving Repr, DecidableEq

/-- With validated measurements asked for and a validity duration stored, only
valid results are sent, each with that duration as validity status; else all of
them, without one. -/
@[req "REQ-38331-5.7.10.3-002" "REQ-38331-5.7.10.3-003" "REQ-38331-5.7.10.3-006"
  "REQ-38331-5.7.10.3-007"]
def idleResults (validatedRequested : Bool) (validityDuration : Option Nat)
    (rs : List IdleResult) : List SentResult :=
  match validatedRequested, validityDuration with
  | true, some d => (rs.filter (·.stillValid)).map fun r => ⟨r.frequency, some d⟩
  | _, _ => rs.map fun r => ⟨r.frequency, none⟩

structure IdleVars where
  report : List IdleResult
  validityDuration : Option Nat
  deriving Repr, DecidableEq

/-- Delivery discards the report and the validity duration. -/
@[req "REQ-38331-5.7.10.3-004" "REQ-38331-5.7.10.3-005" "REQ-38331-5.7.10.3-008"
  "REQ-38331-5.7.10.3-009"]
def idleAfterResponse (delivered : Bool) (v : IdleVars) : IdleVars :=
  if delivered then ⟨[], none⟩ else v

/-- Reselection results, restricted to the configured carriers if a list is
present, and to valid ones with their validity status when asked. -/
@[req "REQ-38331-5.7.10.3-010" "REQ-38331-5.7.10.3-011" "REQ-38331-5.7.10.3-012"
  "REQ-38331-5.7.10.3-013"]
def reselectionResults (validatedRequested : Bool) (validityDuration : Option Nat)
    (carriers : Option (List Nat)) (rs : List IdleResult) : List SentResult :=
  (idleResults validatedRequested validityDuration rs).filter fun r =>
    carriers.all (·.contains r.frequency)

theorem validated_results_carry_validity (d : Nat) (cs : Option (List Nat))
    (rs : List IdleResult) :
    ∀ r ∈ reselectionResults true (some d) cs rs, r.validityStatus = some d := by
  intro r hr
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hr).1
  rfl

/-! ### Logged measurements, sent in pieces -/

/-- The oldest entries that fit, and whether more remain. -/
@[req "REQ-38331-5.7.10.3-018" "REQ-38331-5.7.10.3-019" "REQ-38331-5.7.10.3-052"
  "REQ-38331-5.7.10.3-053"]
def logResponse {α : Type} (log : List α) (fits : Nat) : List α × Bool :=
  (log.take fits, !(log.drop fits).isEmpty)

/-- `VarLogMeasReport`. -/
structure LogVar (α : Type) where
  absoluteTimeInfo : Nat
  traceReference : Nat
  traceRecordingSessionRef : Nat
  tceId : Nat
  log : List α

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
def logReport {α : Type} (v : LogVar α) (fits : Nat) : LogReport α :=
  { absoluteTimeStamp := v.absoluteTimeInfo, traceReference := v.traceReference,
    traceRecordingSessionRef := v.traceRecordingSessionRef, tceId := v.tceId,
    logMeasInfoList := (logResponse v.log fits).1,
    logMeasAvailable := (logResponse v.log fits).2 }

/-- The entries kept after a confirmed delivery. -/
@[req "REQ-38331-5.7.10.3-055"]
def logAfterDelivery {α : Type} (log : List α) (fits : Nat) : List α := log.drop fits

structure CsiLogConfig (α : Type) where
  id : Nat
  entries : List α

structure CsiLogCell (α : Type) where
  cell : Nat
  configs : List (CsiLogConfig α)

/-- The delivered CSI entries are discarded, then the configurations without
entries, then the cells without configurations. -/
@[req "REQ-38331-5.7.10.3-057"]
def csiAfterDelivery {α : Type} [BEq α] (sent : List α) (cells : List (CsiLogCell α)) :
    List (CsiLogCell α) :=
  (cells.map fun c => { c with
    configs := (c.configs.map fun k => { k with entries := k.entries.filter (!sent.contains ·) })
      |>.filter (!·.entries.isEmpty) }).filter (!·.configs.isEmpty)

theorem csi_no_empty_cell {α : Type} [BEq α] (sent : List α) (cells : List (CsiLogCell α)) :
    ∀ c ∈ csiAfterDelivery sent cells, c.configs.isEmpty = false := by
  intro c hc
  simpa using (List.mem_filter.1 hc).2

/-- Sent and kept entries make up the log, in order: nothing is lost or sent
twice. -/
theorem log_split {α : Type} (log : List α) (n : Nat) :
    (logResponse log n).1 ++ logAfterDelivery log n = log :=
  List.take_append_drop n log

theorem log_more_iff {α : Type} (log : List α) (n : Nat) :
    (logResponse log n).2 = true ↔ n < log.length := by
  simp [logResponse]

/-- Which kinds of location information remain to be fetched. -/
@[req "REQ-38331-5.7.10.3-020" "REQ-38331-5.7.10.3-021"]
def remainingKinds (rest : List (Bool × Bool)) : Bool × Bool :=
  (rest.any (·.1), rest.any (·.2))

/-! ### Random access, success reports, location and flight path -/

structure RaReportEntry where
  sdtFailedAt : Option Nat := none
  content : Nat := 0
  deriving Repr, DecidableEq

/-- The list goes as stored, with the time since a failed SDT, and is
discarded on delivery. -/
@[req "REQ-38331-5.7.10.3-022" "REQ-38331-5.7.10.3-023"]
def raReportResponse (now : Nat) (l : List RaReportEntry) : List (Option Nat × Nat) :=
  l.map fun e => (e.sdtFailedAt.map (now - ·), e.content)

/-- The user plane interruption of a DAPS handover. -/
@[req "REQ-38331-5.7.10.3-044"]
def upInterruptionTime (lastSource firstNewTarget : Nat) : Nat := firstNewTarget - lastSource

@[req "REQ-38331-5.7.10.3-045" "REQ-38331-5.7.10.3-046"]
def successHoResponse (now : Nat) (fromMobilityCommand : Bool) (r : Report) : Option Nat × Nat :=
  (if fromMobilityCommand then some (timeSince now r) else none, r.content)

@[req "REQ-38331-5.7.10.3-051"]
def flightPath {α : Type} (maxWaypoints : Nat) (path : List α) : List α := path.take maxWaypoints

theorem flight_path_bounded {α : Type} (n : Nat) (p : List α) : (flightPath n p).length ≤ n :=
  List.length_take_le _ _

/-! ### Mobility history -/

structure Visit where
  cell : Nat
  timeSpent : Nat
  scgActive : Option Nat := none
  deriving Repr, DecidableEq

/-- Add an entry for the cell just left, newest first, dropping the oldest ones
when the list is full. -/
@[req "REQ-38331-5.7.10.3-036" "REQ-38331-5.7.10.3-037"]
def addVisit (maxEntries cell entered now : Nat) (history : List Visit) : List Visit :=
  ({ cell, timeSpent := now - entered } :: history).take maxEntries

theorem history_bounded (n c e t : Nat) (h : List Visit) : (addVisit n c e t h).length ≤ n :=
  List.length_take_le _ _

/-- The current PSCell entry: time spent in it, and the accumulated time its
SCG was activated, from the activation spans. -/
@[req "REQ-38331-5.7.10.3-038" "REQ-38331-5.7.10.3-039" "REQ-38331-5.7.10.3-041"
  "REQ-38331-5.7.10.3-042"]
def psCellVisit (cell entered now : Nat) (activeSpans : Option (List (Nat × Nat))) : Visit :=
  { cell, timeSpent := now - entered,
    scgActive := activeSpans.map fun l => (l.map fun x => x.2 - x.1).sum }

/-- The time without a PSCell, counted from its last release, or from the
connection to the PCell if none was released. -/
@[req "REQ-38331-5.7.10.3-040" "REQ-38331-5.7.10.3-043"]
def withoutPsCell (now connected : Nat) (lastRelease : Option Nat) : Nat :=
  now - lastRelease.getD connected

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

structure RaVar where
  ids : List Nat := []
  entries : List Nat := []
  deriving Repr, DecidableEq

structure RaLimits where
  maxReports : Nat
  maxIds : Nat

/-- The variable is cleared when the current PLMN (or SNPN) is not one of
those it was collected in. -/
@[req "REQ-38331-5.7.10.4-002"]
def clearIfForeign (current : Nat) (v : RaVar) : RaVar :=
  if !v.entries.isEmpty && !v.ids.contains current then {} else v

/-- The identities stored with the report: the equivalent PLMNs or SNPNs when
the UE has stored some, else the selected one. -/
@[req "REQ-38331-5.7.10.4-003" "REQ-38331-5.7.10.4-004" "REQ-38331-5.7.10.4-014"
  "REQ-38331-5.7.10.4-015"]
def storedIdentities (maxIds current : Nat) (equivalents : List Nat) : List Nat :=
  (if equivalents.isEmpty then [current] else equivalents).take maxIds

/-- Append an entry if there is room for it and for the identities. -/
def record (lim : RaLimits) (current : Nat) (equivalents : List Nat) (entry : Nat) (v : RaVar) :
    RaVar :=
  let v := clearIfForeign current v
  if v.entries.length < lim.maxReports ∧
      (v.ids.length < lim.maxIds ∨ equivalents.all v.ids.contains) then
    { ids := storedIdentities lim.maxIds current equivalents,
      entries := v.entries ++ [entry] }
  else v

/-- The report never outgrows its limit. -/
theorem record_bounded (lim : RaLimits) (c : Nat) (eq : List Nat) (e : Nat) (v : RaVar)
    (h : v.entries.length ≤ lim.maxReports) :
    (record lim c eq e v).entries.length ≤ lim.maxReports := by
  have hc : (clearIfForeign c v).entries.length ≤ lim.maxReports := by
    unfold clearIfForeign
    split
    · simp
    · exact h
  unfold record
  simp only
  split
  · rename_i hh
    simp
    omega
  · exact hc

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

/-- A new entry, in either access mode, names the purpose of the procedure and
carries the information of 5.7.10.5. -/
@[req "REQ-38331-5.7.10.4-012" "REQ-38331-5.7.10.4-013" "REQ-38331-5.7.10.4-023"
  "REQ-38331-5.7.10.4-024"]
def raEntry {α : Type} (p : RaProcedure α) : RaEntry α :=
  let cellId := cellIdentity p.globalCellId p.pci p.carrier
  let isGlobalPsCell := match cellId with
    | .global id _ => p.psCell = some id
    | .physical _ _ => false
  { cellId, spCellId := spCellId p.spCellSupported p.cell p.pCell p.psCell isGlobalPsCell,
    raPurpose := p.purpose, raInformationCommon := p.information,
    sdt := (sdtFailure p.sdtSupported p.sdtFailureCause,
      sdtEvaluation p.sdtSupported p.sdtNotMet) }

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
  deriving Repr, DecidableEq

/-- The frequency description of the resources of the UL BWP used; the 2-step
ones are given for contention based resources that were used. -/
@[req "REQ-38331-5.7.10.5-002" "REQ-38331-5.7.10.5-003" "REQ-38331-5.7.10.5-004"]
def frequencyInfo (pointA : Nat) (bwps : List UlBwp) (used : Nat) (contentionBased : Bool)
    (msgARo : Option (Nat × Nat)) : Option FrequencyInfo :=
  (bwps.find? (·.id == used)).map fun b =>
    ⟨pointA, b.locationAndBandwidth, b.subcarrierSpacing,
      if contentionBased then msgARo else none⟩

inductive MsgASpacing where
  | msgA (scs : Nat)
  | msgAFromPrachIndex (scs : Nat)
  | msg1 (scs : Nat)
  deriving Repr, DecidableEq

/-- The 2-step subcarrier spacing as configured, else derived from the PRACH
configuration index when only 2-step resources are in the BWP, else that of the
4-step resources. -/
@[req "REQ-38331-5.7.10.5-005" "REQ-38331-5.7.10.5-006" "REQ-38331-5.7.10.5-007"]
def msgASpacing (configured : Option Nat) (onlyTwoStep : Bool) (fromIndex msg1 : Nat) :
    MsgASpacing :=
  match configured with
  | some v => .msgA v
  | none => if onlyTwoStep then .msgAFromPrachIndex fromIndex else .msg1 msg1

/-- The same spacing is given with the contention free resources. -/
@[req "REQ-38331-5.7.10.5-017" "REQ-38331-5.7.10.5-018" "REQ-38331-5.7.10.5-019"]
def cfraMsgASpacing (contentionFree : Bool) (configured : Option Nat) (onlyTwoStep : Bool)
    (fromIndex msg1 : Nat) : Option MsgASpacing :=
  if contentionFree then some (msgASpacing configured onlyTwoStep fromIndex msg1) else none

inductive Msg1Spacing where
  | msg1 (scs : Nat)
  | msg1FromPrachIndex (scs : Nat)
  deriving Repr, DecidableEq

/-- The 4-step subcarrier spacing when configured and different from the 2-step
one; otherwise the one derived from the PRACH configuration index, unless the
2-step report already derived the same. -/
@[req "REQ-38331-5.7.10.5-010" "REQ-38331-5.7.10.5-011"]
def msg1Spacing (configured : Option Nat) (fromIndex : Nat) (msgAScs msgAFromIndex : Option Nat) :
    Option Msg1Spacing :=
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

/-- A 4-step frequency start or FDM value is given only when it differs from
the 2-step one. -/
@[req "REQ-38331-5.7.10.5-008" "REQ-38331-5.7.10.5-009"]
def differingValue (msg1 msgA : Option Nat) : Option Nat := if msg1 = msgA then none else msg1

structure CfraResources where
  /-- `msg1-FrequencyStartCFRA` and `msg1-FDMCFRA`. -/
  msg1 : Option (Nat × Nat)
  /-- `msgA-RO-FrequencyStartCFRA` and `msgA-RO-FDMCFRA`. -/
  msgARo : Option (Nat × Nat)
  /-- The MCS and PUSCH occasion parameters of msgA. -/
  msgAPusch : Option Nat
  deriving Repr, DecidableEq

/-- The contention free resources are described when they were used. -/
@[req "REQ-38331-5.7.10.5-012" "REQ-38331-5.7.10.5-015" "REQ-38331-5.7.10.5-016"]
def cfraResources (contentionFree : Bool) (msg1 msgARo : Option (Nat × Nat))
    (msgAPusch : Option Nat) : CfraResources :=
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

/-- The preamble partition of the last used feature combination. -/
@[req "REQ-38331-5.7.10.5-027" "REQ-38331-5.7.10.5-028"]
def partitionFields (used : List (Nat × Nat)) : Option (Nat × Nat) := used.getLast?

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

structure HoOutcome where
  t304Over : Bool := false
  t310Over : Bool := false
  t312Over : Bool := false
  dapsSourceRlf : Bool := false
  deriving Repr, DecidableEq

inductive ShrCause where
  | t304
  | t310
  | t312
  | sourceDapsFailure
  deriving Repr, DecidableEq

/-- The report is stored if at least one condition holds; its causes are those
conditions. -/
def shrCauses (o : HoOutcome) : List ShrCause :=
  (if o.t304Over then [.t304] else []) ++ (if o.t310Over then [.t310] else [])
    ++ (if o.t312Over then [.t312] else [])
    ++ (if o.dapsSourceRlf then [.sourceDapsFailure] else [])

structure ShrReport where
  causes : List ShrCause
  content : Nat
  deriving Repr, DecidableEq

/-- A new successful handover report replaces the stored one. -/
@[req "REQ-38331-5.7.10.6-002"]
def newShrReport (stored : Option ShrReport) (o : HoOutcome) (content : Nat) : Option ShrReport :=
  if (shrCauses o).isEmpty then stored else some ⟨shrCauses o, content⟩

theorem ordinary_handover_not_stored (s : Option ShrReport) (c : Nat) :
    newShrReport s {} c = s := rfl

/-- A cell with its measurements. -/
structure MeasuredCell where
  identity : Option (Nat ⊕ (Nat × Nat))
  cellResults : List Int
  rsIndexResults : List (Nat × Int)
  deriving Repr, DecidableEq

structure SourcePCellInfo where
  cell : MeasuredCell
  /-- `resultsSSB-Indexes` of `sourceCellMeasL1`. -/
  l1Results : Option (List (Nat × Int))
  deriving Repr, DecidableEq

/-- The source PCell, with its L1 results for an MCG LTM configured source. -/
@[req "REQ-38331-5.7.10.6-003" "REQ-38331-5.7.10.6-004" "REQ-38331-5.7.10.6-005"
  "REQ-38331-5.7.10.6-006"]
def sourcePCellInfo (source : MeasuredCell) (ltmReporting : Bool) (l1 : List (Nat × Int)) :
    SourcePCellInfo :=
  ⟨source, if ltmReporting && !l1.isEmpty then some l1 else none⟩

structure SourcePsCellInfo where
  rlfInSourceDaps : Bool
  sourcePsCell : Option MeasuredCell
  deriving Repr, DecidableEq

/-- A radio link failure of the source during DAPS is flagged; a CHO with
candidate SCGs also reports the source PSCell. -/
@[req "REQ-38331-5.7.10.6-007" "REQ-38331-5.7.10.6-008" "REQ-38331-5.7.10.6-009"
  "REQ-38331-5.7.10.6-010"]
def sourcePsCellInfo (dapsRlf choWithScg : Bool) (psCell : MeasuredCell) : SourcePsCellInfo :=
  ⟨dapsRlf, if choWithScg then some psCell else none⟩

@[req "REQ-38331-5.7.10.6-011" "REQ-38331-5.7.10.6-012"]
def targetIdentity (globalId : Option Nat) (pci arfcn : Nat) : Nat ⊕ (Nat × Nat) :=
  match globalId with
  | some g => .inl g
  | none => .inr (pci, arfcn)

/-! ## Successful PSCell change or addition report (5.7.10.7) -/

structure PsOutcome where
  t304Over : Bool := false
  t310Over : Bool := false
  t312Over : Bool := false
  deriving Repr, DecidableEq

inductive SprCause where
  | t304
  | t310
  | t312
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.10.7-014" "REQ-38331-5.7.10.7-016" "REQ-38331-5.7.10.7-017"]
def sprCauses (o : PsOutcome) : List SprCause :=
  (if o.t304Over then [.t304] else []) ++ (if o.t310Over then [.t310] else [])
    ++ (if o.t312Over then [.t312] else [])

structure SprReport where
  causes : List SprCause
  content : Nat
  deriving Repr, DecidableEq

/-- A new report replaces the stored one. -/
@[req "REQ-38331-5.7.10.7-002"]
def newSprReport (stored : Option SprReport) (o : PsOutcome) (content : Nat) : Option SprReport :=
  if (sprCauses o).isEmpty then stored else some ⟨sprCauses o, content⟩

/-- The random access of a slow change is reported with it. -/
@[req "REQ-38331-5.7.10.7-015"]
def sprRaInformation {α : Type} (o : PsOutcome) (common : α) : Option α :=
  if o.t304Over then some common else none

structure PCellInfo where
  pCellId : Nat
  targetPCellId : Option (Nat ⊕ (Nat × Nat))
  cRnti : Option Nat
  deriving Repr, DecidableEq

/-- After a CHO with candidate SCGs, the source and target PCells and the new
C-RNTI; else the PCell. -/
@[req "REQ-38331-5.7.10.7-003" "REQ-38331-5.7.10.7-004" "REQ-38331-5.7.10.7-005"
  "REQ-38331-5.7.10.7-006"]
def pCellInfo (choWithScg : Bool) (sourcePCell pCell : Nat) (target : Nat ⊕ (Nat × Nat))
    (cRnti : Nat) : PCellInfo :=
  if choWithScg then ⟨sourcePCell, some target, some cRnti⟩ else ⟨pCell, none, none⟩

/-- A cell identified globally if known, else by PCI and carrier, with its
measurements. -/
def measuredCell (globalId : Option Nat) (pci arfcn : Nat) (cellResults : List Int)
    (rsIndexResults : List (Nat × Int)) : MeasuredCell :=
  ⟨some (targetIdentity globalId pci arfcn), cellResults, rsIndexResults⟩

/-- The source PSCell is reported for a PSCell change. -/
@[req "REQ-38331-5.7.10.7-007" "REQ-38331-5.7.10.7-008" "REQ-38331-5.7.10.7-009"]
def sourcePsInfo (change : Bool) (globalId : Option Nat) (pci arfcn : Nat)
    (cellResults : List Int) (rsIndexResults : List (Nat × Int)) : Option MeasuredCell :=
  if change then some (measuredCell globalId pci arfcn cellResults rsIndexResults) else none

structure TargetPsInfo where
  cell : MeasuredCell
  timeSinceCpacReconfig : Option Nat
  deriving Repr, DecidableEq

/-- The target PSCell; for a conditional change also the time from the start of
its execution to the reception of the configuration. -/
@[req "REQ-38331-5.7.10.7-010" "REQ-38331-5.7.10.7-011" "REQ-38331-5.7.10.7-012"
  "REQ-38331-5.7.10.7-013"]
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

/-- Cells with SSB results first; cells only measured on CSI-RS are added
once. -/
@[req "REQ-38331-5.7.10.7-020" "REQ-38331-5.7.10.7-021"]
def neighbourList (ssbCells csiRsCells : List Nat) : List Nat :=
  ssbCells ++ csiRsCells.filter fun c => !ssbCells.contains c

theorem neighbour_list_nodup (s c : List Nat) (hs : s.Nodup) (hc : c.Nodup) :
    (neighbourList s c).Nodup := by
  refine List.nodup_append.mpr ⟨hs, hc.filter _, ?_⟩
  intro a ha b hb hab
  subst hab
  have := (List.mem_filter.mp hb).2
  simp [ha] at this

/-- Which of the two execution conditions of a CHO with candidate SCGs was
fulfilled first, and the time between their last events. -/
@[req "REQ-38331-5.7.10.7-022" "REQ-38331-5.7.10.7-023" "REQ-38331-5.7.10.7-024"]
def firstFulfilled (cho cpac : Option Nat) : Option (String × Option Nat) :=
  match cho, cpac with
  | none, none => none
  | some _, none => some ("cho", none)
  | none, some _ => some ("cpac", none)
  | some a, some b =>
    some (if a ≤ b then ("cho", some (b - a)) else ("cpac", some (a - b)))

@[req "REQ-38331-5.7.10.7-025" "REQ-38331-5.7.10.7-026" "REQ-38331-5.7.10.7-027"]
def closingFields (snInitiated : Bool) : List String :=
  ["pCellId", "psCellId"] ++ (if snInitiated then ["sn-InitiatedPSCellChange"] else [])

/-- What was configured for the successful PSCell change report. -/
structure SprConfig where
  sourceSuccessPsConfig : Bool
  targetT304ScgThreshold : Option Nat
  deriving Repr, DecidableEq

/-- After the report is stored, both are released. -/
@[req "REQ-38331-5.7.10.7-028"]
def releaseSprConfig (c : SprConfig) : SprConfig :=
  { c with sourceSuccessPsConfig := false, targetT304ScgThreshold := none }

/-! ## Examples -/

#guard responseSrb false true = .srb6
#guard (logResponse [1, 2, 3] 2) = ([1, 2], true)
#guard ((group [⟨1, false, none, false, none⟩, ⟨1, true, none, false, none⟩,
  ⟨2, false, none, false, none⟩]).map fun g => (perBeam g).sent) = [2, 1]
#guard overThreshold 81 100 80 = true
#guard firstFulfilled (some 7) (some 4) = some ("cpac", some 3)

end FiveGLean.TS38331.UeInfo
