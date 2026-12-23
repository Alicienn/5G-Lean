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
@[req "REQ-38331-5.7.10.2-001" "REQ-38331-5.7.10.3-001"]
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

/-- The random access, radio link failure and connection establishment failure
reports are discarded once delivery is confirmed. -/
@[req "REQ-38331-5.7.10.3-024" "REQ-38331-5.7.10.3-027" "REQ-38331-5.7.10.3-031"
  "REQ-38331-5.7.10.3-035"]
theorem failure_reports_discarded (r : Report) (s : Option Report) :
    afterResponse true (some r) s = none := rfl

/-- The same holds for the successful handover and PSCell change reports. -/
@[req "REQ-38331-5.7.10.3-047" "REQ-38331-5.7.10.3-049"]
theorem success_reports_discarded (r : Report) (s : Option Report) :
    afterResponse true (some r) s = none := rfl

theorem nothing_without_security (req : Bool) (p : Nat) (s : Option Report) :
    included false req p s = none := by
  cases s <;> simp [included, Option.filter]

/-- `timeSinceFailure` and the like: the time elapsed since the event. -/
@[req "REQ-38331-5.7.10.3-025" "REQ-38331-5.7.10.3-028" "REQ-38331-5.7.10.3-032"
  "REQ-38331-5.7.10.3-034"]
def timeSince (now : Nat) (r : Report) : Nat := now - r.at_

/-- The NR radio link failure report has priority; else an E-UTRA one, by a
UE that can report across RATs. -/
@[req "REQ-38331-5.7.10.3-029" "REQ-38331-5.7.10.3-030" "REQ-38331-5.7.10.3-031"]
def rlfSource (crossRat : Bool) (nr eutra : Option Report) : Option (Bool × Report) :=
  match nr with
  | some r => some (false, r)
  | none => if crossRat then eutra.map (true, ·) else none

/-! ### Idle and reselection measurements -/

structure IdleResult where
  frequency : Nat
  stillValid : Bool
  deriving Repr, DecidableEq

/-- With validated measurements asked for and a validity duration stored, only
valid results are sent; else all of them. -/
@[req "REQ-38331-5.7.10.3-002" "REQ-38331-5.7.10.3-003" "REQ-38331-5.7.10.3-006"
  "REQ-38331-5.7.10.3-007"]
def idleResults (validatedRequested durationStored : Bool) (rs : List IdleResult) :
    List IdleResult :=
  if validatedRequested && durationStored then rs.filter (·.stillValid) else rs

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
present, and to valid ones when asked. -/
@[req "REQ-38331-5.7.10.3-010" "REQ-38331-5.7.10.3-011" "REQ-38331-5.7.10.3-012"
  "REQ-38331-5.7.10.3-013"]
def reselectionResults (validated : Bool) (carriers : Option (List Nat)) (rs : List IdleResult) :
    List IdleResult :=
  (idleResults validated true rs).filter fun r => carriers.all (·.contains r.frequency)

theorem validated_results_are_valid (cs : Option (List Nat)) (rs : List IdleResult) :
    ∀ r ∈ reselectionResults true cs rs, r.stillValid = true := by
  intro r hr
  exact (List.mem_filter.mp (List.mem_filter.mp hr).1).2

/-! ### Logged measurements, sent in pieces -/

/-- The trace identification and time fields that open a logged measurement report. -/
structure LogHeader where
  absoluteTimeStamp : Nat
  traceReference : Nat
  traceRecordingSessionRef : Nat
  tceId : Nat
  deriving Repr, DecidableEq

/-- The response carries the values stored in `VarLogMeasReport`. -/
@[req "REQ-38331-5.7.10.3-014" "REQ-38331-5.7.10.3-015" "REQ-38331-5.7.10.3-016"
  "REQ-38331-5.7.10.3-017"]
def logHeader (stored : LogHeader) : LogHeader := stored

/-- The oldest entries that fit, and whether more remain. -/
@[req "REQ-38331-5.7.10.3-018" "REQ-38331-5.7.10.3-019"]
def logResponse {α : Type} (log : List α) (fits : Nat) : List α × Bool :=
  (log.take fits, !(log.drop fits).isEmpty)

/-- The entries kept after a confirmed delivery. -/
@[req "REQ-38331-5.7.10.3-055"]
def logAfterDelivery {α : Type} (log : List α) (fits : Nat) : List α := log.drop fits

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

@[req "REQ-38331-5.7.10.3-052" "REQ-38331-5.7.10.3-053" "REQ-38331-5.7.10.3-057"]
def csiLogResponse {α : Type} := @logResponse α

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

/-- Add an entry, newest first, dropping the oldest ones when the list is
full. -/
@[req "REQ-38331-5.7.10.3-036" "REQ-38331-5.7.10.3-037"]
def addVisit (maxEntries : Nat) (v : Visit) (history : List Visit) : List Visit :=
  (v :: history).take maxEntries

theorem history_bounded (n : Nat) (v : Visit) (h : List Visit) : (addVisit n v h).length ≤ n :=
  List.length_take_le _ _

/-- The current PSCell entry: time spent in it, and how long its SCG was
activated. -/
@[req "REQ-38331-5.7.10.3-038" "REQ-38331-5.7.10.3-039" "REQ-38331-5.7.10.3-041"
  "REQ-38331-5.7.10.3-042"]
def psCellVisit (cell spent : Nat) (scgActive : Option Nat) : Visit := ⟨cell, spent, scgActive⟩

/-- The entry for the time without a PSCell. -/
@[req "REQ-38331-5.7.10.3-040" "REQ-38331-5.7.10.3-043"]
def withoutPsCell (now since : Nat) : Nat := now - since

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

/-- Append an entry if there is room for it and for the identities. -/
@[req "REQ-38331-5.7.10.4-001" "REQ-38331-5.7.10.4-003" "REQ-38331-5.7.10.4-004"]
def record (lim : RaLimits) (current : Nat) (equivalents : List Nat) (entry : Nat) (v : RaVar) :
    RaVar :=
  let v := clearIfForeign current v
  if v.entries.length < lim.maxReports ∧
      (v.ids.length < lim.maxIds ∨ equivalents.all v.ids.contains) then
    { ids := (if equivalents.isEmpty then [current] else equivalents).take lim.maxIds,
      entries := v.entries ++ [entry] }
  else v

@[req "REQ-38331-5.7.10.4-014" "REQ-38331-5.7.10.4-015"]
def recordSnpn := record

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

/-- The `spCellId` that goes with the cell of the random access. -/
@[req "REQ-38331-5.7.10.4-005" "REQ-38331-5.7.10.4-006" "REQ-38331-5.7.10.4-007"]
def spCellId (cell : RaCell) (pCell : Nat) (psCell : Option Nat) (cellIdIsGlobalPsCell : Bool) :
    Option Nat :=
  match cell with
  | .pCell => none
  | .mcgSCell => some pCell
  | .scgSCell => some (psCell.getD pCell)
  | .psCell => if cellIdIsGlobalPsCell then none else some pCell

@[req "REQ-38331-5.7.10.4-016" "REQ-38331-5.7.10.4-017" "REQ-38331-5.7.10.4-018"]
def snpnCellIds := spCellId

/-- The fields of a new entry, besides the identities. -/
@[req "REQ-38331-5.7.10.4-008" "REQ-38331-5.7.10.4-009" "REQ-38331-5.7.10.4-010"
  "REQ-38331-5.7.10.4-011"]
def sdtFields (sdtFailed causeSupported notMet : Bool) : List String :=
  (if sdtFailed then "sdt-Failed" :: (if causeSupported then ["sdt-FailureCause"] else []) else [])
    ++ (if causeSupported && notMet then ["sdt-DL-Rsrp-Info", "sdt-UL-DataVolume"] else [])

@[req "REQ-38331-5.7.10.4-019" "REQ-38331-5.7.10.4-020" "REQ-38331-5.7.10.4-021"
  "REQ-38331-5.7.10.4-022"]
def snpnSdtFields := sdtFields

@[req "REQ-38331-5.7.10.4-012" "REQ-38331-5.7.10.4-013" "REQ-38331-5.7.10.4-023"
  "REQ-38331-5.7.10.4-024"]
def entryFields (sdt : List String) : List String := "raPurpose" :: "ra-InformationCommon" :: sdt

/-- The information may be discarded 48 hours after the last entry. -/
@[req "REQ-38331-5.7.10.4-025" "REQ-38331-5.7.10.6-013" "REQ-38331-5.7.10.7-029"]
def mayDiscard (hoursSinceLastEntry : Nat) : Bool := 48 ≤ hoursSinceLastEntry

/-! ## The random access information (5.7.10.5) -/

/-- The frequency description of the random access resources. -/
@[req "REQ-38331-5.7.10.5-001" "REQ-38331-5.7.10.5-002" "REQ-38331-5.7.10.5-003"
  "REQ-38331-5.7.10.5-004"]
def commonFields (twoStep : Bool) : List String :=
  ["absoluteFrequencyPointA", "locationAndBandwidth", "subcarrierSpacing"]
    ++ (if twoStep then ["msgA-RO-FrequencyStart", "msgA-RO-FDM", "msgA-SubcarrierSpacing"] else [])

inductive ScsSource where
  | configured
  | fromPrachIndex
  /-- `msg1-SubcarrierSpacing` of the 4-step resources. -/
  | msg1
  deriving Repr, DecidableEq

/-- The subcarrier spacing is reported as configured, else derived from the
PRACH configuration index when only that kind of resources is in the BWP. -/
@[req "REQ-38331-5.7.10.5-005" "REQ-38331-5.7.10.5-006" "REQ-38331-5.7.10.5-010"
  "REQ-38331-5.7.10.5-011"]
def scsSource (configured onlyThisType : Bool) : ScsSource :=
  if configured then .configured else if onlyThisType then .fromPrachIndex else .msg1

@[req "REQ-38331-5.7.10.5-019"]
theorem msg1_spacing_when_neither : scsSource false false = .msg1 := rfl

@[req "REQ-38331-5.7.10.5-007" "REQ-38331-5.7.10.5-008" "REQ-38331-5.7.10.5-009"]
def msg1Fields (used : Bool) : List String :=
  if used then ["msg1-SubcarrierSpacing", "msg1-FrequencyStart", "msg1-FDM"] else []

@[req "REQ-38331-5.7.10.5-012" "REQ-38331-5.7.10.5-013" "REQ-38331-5.7.10.5-014"]
def cfraFields (used configured onlyThisType : Bool) : List String × ScsSource :=
  (if used then ["msg1-FrequencyStartCFRA", "msg1-FDMCFRA"] else [],
    scsSource configured onlyThisType)

@[req "REQ-38331-5.7.10.5-015" "REQ-38331-5.7.10.5-016" "REQ-38331-5.7.10.5-017"
  "REQ-38331-5.7.10.5-018"]
def twoStepCfraFields (used configured onlyThisType : Bool) : List String × ScsSource :=
  (if used then ["msgA-RO-FrequencyStartCFRA", "msgA-RO-FDMCFRA", "msgA-PUSCH"] else [],
    scsSource configured onlyThisType)

/-- `msgA-TransMax`: the dedicated value for a reconfiguration with sync or an
LTM switch, else the common one. -/
@[req "REQ-38331-5.7.10.5-021" "REQ-38331-5.7.10.5-022"]
def msgATransMax (syncOrLtm : Bool) (dedicated common : Option Nat) : Option Nat :=
  if syncOrLtm && dedicated.isSome then dedicated else common

@[req "REQ-38331-5.7.10.5-024" "REQ-38331-5.7.10.5-025" "REQ-38331-5.7.10.5-026"]
def onDemandSiFields (siRequest success : Bool) : List String :=
  if siRequest then
    ["intendedSIBs", "ssbsForSI-Acquisition"] ++ (if success then ["onDemandSISuccess"] else [])
  else []

@[req "REQ-38331-5.7.10.5-027" "REQ-38331-5.7.10.5-028"]
def partitionFields (startPreamble preamblesPerSsb : Nat) : Nat × Nat :=
  (startPreamble, preamblesPerSsb)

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

/-- One `perRAInfo` entry: the number of successive attempts, and the attempts
not blocked by LBT, in order. -/
@[req "REQ-38331-5.7.10.5-029" "REQ-38331-5.7.10.5-030" "REQ-38331-5.7.10.5-031"
  "REQ-38331-5.7.10.5-032"]
def perBeam (g : List Attempt) : PerBeam :=
  { beam := (g.head?.map (·.beam)).getD 0, sent := g.length, allBlocked := g.all (·.lbtFailed),
    attempts := g.filter (!·.lbtFailed) }

/-- The report counts every attempt exactly once. -/
theorem attempts_counted (l : List Attempt) :
    (((group l).map perBeam).map (·.sent)).sum = l.length := by
  conv => rhs; rw [← group_flatten l]
  rw [List.length_flatten, List.map_map]
  rfl

@[req "REQ-38331-5.7.10.5-033" "REQ-38331-5.7.10.5-034" "REQ-38331-5.7.10.5-035"]
def contentionFields (resolved : Bool) (fellBack : Bool) : Bool × Bool := (!resolved, fellBack)

@[req "REQ-38331-5.7.10.5-036" "REQ-38331-5.7.10.5-037"]
def dlRsrpAboveThreshold (rsrp threshold : Int) : Bool := decide (threshold < rsrp)

@[req "REQ-38331-5.7.10.5-038" "REQ-38331-5.7.10.5-039" "REQ-38331-5.7.10.5-040"
  "REQ-38331-5.7.10.5-041"]
def perCsiRs := perBeam

@[req "REQ-38331-5.7.10.5-042"]
def lbtFailureCount (l : List Attempt) : Nat := (l.filter (·.lbtFailed)).length

@[req "REQ-38331-5.7.10.5-043" "REQ-38331-5.7.10.5-044"]
def attemptedBwps (lbtFailedBwpsInOrder : List (Nat × Nat)) : List (Nat × Nat) :=
  lbtFailedBwpsInOrder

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

/-- The report is stored if at least one condition holds; its causes are those
conditions. -/
def shrCauses (o : HoOutcome) : List String :=
  (if o.t304Over then ["t304-cause"] else []) ++ (if o.t310Over then ["t310-cause"] else [])
    ++ (if o.t312Over then ["t312-cause"] else [])
    ++ (if o.dapsSourceRlf then ["sourceDAPS-Failure"] else [])

/-- A new successful handover report replaces the stored one. -/
@[req "REQ-38331-5.7.10.6-001" "REQ-38331-5.7.10.6-002"]
def newShrReport (_stored : List String) (o : HoOutcome) : List String := shrCauses o

def shrStored (o : HoOutcome) : Bool := !(shrCauses o).isEmpty

theorem ordinary_handover_not_stored : shrStored {} = false := by decide

@[req "REQ-38331-5.7.10.6-003" "REQ-38331-5.7.10.6-004" "REQ-38331-5.7.10.6-005"
  "REQ-38331-5.7.10.6-006"]
def sourcePCellFields (ltmL1 : Bool) : List String :=
  ["sourcePCellID", "sourceCellMeas", "rsIndexResults"]
    ++ (if ltmL1 then ["resultsSSB-Indexes"] else [])

@[req "REQ-38331-5.7.10.6-007" "REQ-38331-5.7.10.6-008" "REQ-38331-5.7.10.6-009"
  "REQ-38331-5.7.10.6-010"]
def sourcePsCellFields (dapsRlf choWithScg : Bool) : List String :=
  (if dapsRlf then ["rlf-InSourceDAPS"] else [])
    ++ (if choWithScg then ["sourcePSCellId", "sourcePSCellMeas", "rsIndexResults"] else [])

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

@[req "REQ-38331-5.7.10.7-001" "REQ-38331-5.7.10.7-002" "REQ-38331-5.7.10.7-014"
  "REQ-38331-5.7.10.7-016"]
def sprCauses (o : PsOutcome) : List String :=
  (if o.t304Over then ["t304-cause"] else []) ++ (if o.t310Over then ["t310-cause"] else [])
    ++ (if o.t312Over then ["t312-cause"] else [])

@[req "REQ-38331-5.7.10.7-015" "REQ-38331-5.7.10.7-017"]
def sprExtras (o : PsOutcome) : List String :=
  (if o.t304Over then ["ra-InformationCommon"] else [])

@[req "REQ-38331-5.7.10.7-003" "REQ-38331-5.7.10.7-004" "REQ-38331-5.7.10.7-005"
  "REQ-38331-5.7.10.7-006"]
def pCellFields (choWithScg : Bool) : List String :=
  if choWithScg then ["pCellId", "targetPCellId", "c-RNTI"] else ["pCellId"]

@[req "REQ-38331-5.7.10.7-007" "REQ-38331-5.7.10.7-008" "REQ-38331-5.7.10.7-009"]
def sourcePsFields (change : Bool) : List String :=
  if change then ["sourcePSCellId", "sourcePSCellMeas", "rsIndexResults"] else []

@[req "REQ-38331-5.7.10.7-010" "REQ-38331-5.7.10.7-011" "REQ-38331-5.7.10.7-012"
  "REQ-38331-5.7.10.7-013"]
def targetPsFields (conditional : Bool) : List String :=
  ["targetPSCellID", "targetPSCellMeas", "rsIndexResults"]
    ++ (if conditional then ["timeSinceCPAC-Reconfig"] else [])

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
