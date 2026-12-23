/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS37355.Procedures

/-!
# TS 37.355 clauses 6.1, 6.3, 6.4.1 and 6.4.2: field presence and common positioning elements

How a target treats an absent field, and the rules of the common information elements: the kind
of location answer, periodic and triggered reporting, response time and accuracy, early fix,
location errors and abort causes.
-/

namespace FiveGLean.TS37355.Common

open FiveGLean.Spec

/-! ## Field presence (6.1) -/

/-- The ASN.1 need codes of optional fields: keep the current value, or discard it. -/
inductive Need where
  | on
  | or
  deriving DecidableEq, Repr

/-- The value a target uses after receiving a message: the received one if present; otherwise the
previous one, unless the field is of the kind whose absence removes it. -/
@[req "REQ-37355-6.1-001" "REQ-37355-6.1-003" "REQ-37355-6.1-004"]
def applyField {α : Type} (need : Need) (current received : Option α) : Option α :=
  match received, need with
  | some v, _ => some v
  | none, .on => current
  | none, .or => none

theorem applyField_absent_on {α : Type} (c : Option α) : applyField .on c none = c := rfl

theorem applyField_absent_or {α : Type} (c : Option α) : applyField .or c none = none := rfl

theorem applyField_present {α : Type} (n : Need) (c : Option α) (v : α) :
    applyField n c (some v) = some v := by
  cases n <;> rfl

/-- Every optional field has a stated behaviour on absence. -/
@[req "REQ-37355-6.1-002"]
def absenceBehaviour : Need → String
  | .on => "keep the current value"
  | .or => "discard the current value"

/-- The common request information elements are always included. -/
@[req "REQ-37355-6.3-001"]
structure RequestCommonIes (α : Type) where
  common : α
  deriving Repr

/-! ## Common lower level elements (6.4.1) -/

/-- An ellipsoid point with altitude and uncertainty: a vertical confidence, when present,
leaves `confidence` to express the horizontal one. -/
structure Ellipsoid where
  confidence : Fin 101
  vConfidence : Option (Fin 101) := none
  deriving Repr

/-- The confidence that applies horizontally, and the one that applies vertically. -/
@[req "REQ-37355-6.4.1-001"]
def Ellipsoid.confidences (e : Ellipsoid) : Nat × Nat :=
  (e.confidence.val, (e.vConfidence.getD e.confidence).val)

theorem Ellipsoid.horizontal_is_confidence (e : Ellipsoid) :
    e.confidences.1 = e.confidence.val := rfl

/-! ## Segmentation and access dependent fields (6.4.2) -/

/-- The bits of `lpp-message-segmentation-req`: server to target and target to server. -/
structure SegmentationRequest where
  serverToTarget : Bool
  targetToServer : Bool
  deriving Repr

/-- The segmentation information may be used by the target only when the server asked for it with
the target-to-server bit. -/
@[req "REQ-37355-6.4.2-001" "REQ-37355-6.4.2-004" "REQ-37355-6.4.2-040"]
def segmentationFieldAllowed : Option SegmentationRequest → Bool
  | some r => r.targetToServer
  | none => false

/-- The kind of access of the user plane. -/
inductive Access where
  | eutraOrNbIot
  | nr
  | other
  deriving DecidableEq, Repr

/-- The E-UTRA user plane field is present for E-UTRA and NB-IoT only, the NR one for NR only. -/
@[req "REQ-37355-6.4.2-003" "REQ-37355-6.4.2-005"]
def accessFields (a : Access) : Bool × Bool := (a == .eutraOrNbIot, a == .nr)

theorem accessFields_exclusive (a : Access) : ¬((accessFields a).1 ∧ (accessFields a).2) := by
  cases a <;> simp [accessFields]

/-- A UE that starts or stops acting as a remote UE may send capabilities saying so. -/
@[req "REQ-37355-6.4.2-002"]
def remoteUeIndication (wasRemote isRemote : Bool) : Option Bool :=
  if wasRemote = isRemote then none else some isRemote

/-! ## Location information type -/

/-- What the server asks the target to return. -/
inductive LocationInfoType where
  | estimateRequired
  | measurementsRequired
  | estimatePreferred
  | measurementsPreferred
  | estimateAndMeasurements
  deriving DecidableEq, Repr

/-- What a target returns: an estimate, measurements, or an error saying what is impossible. -/
structure Answer where
  estimate : Bool
  measurements : Bool
  error : Bool
  deriving DecidableEq, Repr

/-- The answer of a target that can (`canEstimate`) or cannot determine a location and can
(`canMeasure`) or cannot take measurements. -/
@[req "REQ-37355-6.4.2-006" "REQ-37355-6.4.2-007"]
def answerRequired (t : LocationInfoType) (canEstimate canMeasure : Bool) : Answer :=
  match t with
  | .estimateRequired => ⟨canEstimate, false, !canEstimate⟩
  | .measurementsRequired => ⟨false, canMeasure, !canMeasure⟩
  | _ => ⟨false, false, false⟩

/-- A preferred kind falls back on the other one. -/
@[req "REQ-37355-6.4.2-008" "REQ-37355-6.4.2-009"]
def answerPreferred (t : LocationInfoType) (canEstimate canMeasure : Bool) : Answer :=
  match t with
  | .estimatePreferred => ⟨canEstimate, !canEstimate && canMeasure, !canEstimate && !canMeasure⟩
  | .measurementsPreferred =>
    ⟨!canMeasure && canEstimate, canMeasure, !canEstimate && !canMeasure⟩
  | _ => ⟨false, false, false⟩

/-- A PRU returns both, or says which is missing. -/
@[req "REQ-37355-6.4.2-010"]
def answerBoth (canEstimate canMeasure : Bool) : Answer :=
  ⟨canEstimate, canMeasure, !canMeasure⟩

/-- The answer to any location information type. -/
def answer (t : LocationInfoType) (canEstimate canMeasure : Bool) : Answer :=
  match t with
  | .estimateRequired | .measurementsRequired => answerRequired t canEstimate canMeasure
  | .estimatePreferred | .measurementsPreferred => answerPreferred t canEstimate canMeasure
  | .estimateAndMeasurements => answerBoth canEstimate canMeasure

/-- With both abilities no error is reported; with neither an error always is. -/
@[req "REQ-37355-6.4.2-006" "REQ-37355-6.4.2-007"]
theorem answer_error_cases (t : LocationInfoType) :
    (answer t true true).error = false ∧ (answer t false false).error = true := by
  cases t <;> decide

/-! ## Triggered and periodic reporting -/

/-- When a target stops reporting. -/
inductive StopCondition where
  | afterDuration (seconds : Nat)
  | untilAbortOrError
  | afterReports (n : Nat)
  | untilAbort
  deriving DecidableEq, Repr

/-- Triggered reporting goes on for the reporting duration; zero means unlimited. -/
@[req "REQ-37355-6.4.2-011"]
def triggeredStop (duration : Nat) : StopCondition :=
  if duration = 0 then .untilAbortOrError else .afterDuration duration

/-- The number of periodic reports, `none` for infinite. A sender never uses the value `ra1` nor
`noPeriodicalReporting`, so the values it can send are 2, 4, ... 64 and infinite. -/
@[req "REQ-37355-6.4.2-014" "REQ-37355-6.4.2-015"]
inductive SentAmount where
  | times (log2 : Fin 6)
  | infinite
  deriving DecidableEq, Repr

def SentAmount.value : SentAmount → Option Nat
  | .times k => some (2 ^ (k.val + 1))
  | .infinite => none

@[req "REQ-37355-6.4.2-014"]
theorem SentAmount.never_one (a : SentAmount) : a.value ≠ some 1 := by
  cases a with
  | times k => simp [SentAmount.value]
  | infinite => simp [SentAmount.value]

/-- Periodic reporting stops after the requested number of reports, or only on an Abort when the
number is infinite. -/
@[req "REQ-37355-6.4.2-013" "REQ-37355-6.4.2-039"]
def periodicStop : Option Nat → StopCondition
  | some n => .afterReports n
  | none => .untilAbort

/-! ## Additional information -/

/-- What may be returned besides what was asked. -/
@[req "REQ-37355-6.4.2-016" "REQ-37355-6.4.2-017"]
def returned {α : Type} [DecidableEq α] (mayReturnMore : Bool) (asked extra : List α) : List α :=
  if mayReturnMore then asked ++ extra else asked

theorem returned_only_asked {α : Type} [DecidableEq α] (asked extra : List α) :
    returned false asked extra = asked := rfl

/-! ## Request fields that are ignored -/

/-- The parts of a location information request that decide which fields are ignored. -/
structure Request where
  periodicalReporting : Bool := false
  responseTime : Option (Nat × Nat) := none
  responseTimeNb : Option (Nat × Nat) := none
  triggeredReporting : Option Nat := none
  horizontalAccuracy : Option Nat := none
  verticalAccuracy : Option Nat := none
  horizontalAccuracyExt : Option Nat := none
  verticalAccuracyExt : Option Nat := none
  deriving Repr, DecidableEq

/-- Triggered reporting is ignored when periodic reporting or a response time is given. -/
@[req "REQ-37355-6.4.2-012"]
def Request.effectiveTriggered (r : Request) : Option Nat :=
  if r.periodicalReporting || r.responseTime.isSome || r.responseTimeNb.isSome then none
  else r.triggeredReporting

/-- The response times are ignored when periodic reporting is requested. -/
@[req "REQ-37355-6.4.2-018" "REQ-37355-6.4.2-024"]
def Request.effectiveResponseTimes (r : Request) : Option (Nat × Nat) × Option (Nat × Nat) :=
  if r.periodicalReporting then (none, none) else (r.responseTime, r.responseTimeNb)

/-- A high accuracy value is ignored when the basic one is given. -/
@[req "REQ-37355-6.4.2-029" "REQ-37355-6.4.2-030"]
def Request.effectiveExt (r : Request) : Option Nat × Option Nat :=
  (if r.horizontalAccuracy.isSome then none else r.horizontalAccuracyExt,
    if r.verticalAccuracy.isSome then none else r.verticalAccuracyExt)

/-- What a server sends: it leaves out every field that the target would ignore. -/
@[req "REQ-37355-6.4.2-012" "REQ-37355-6.4.2-018" "REQ-37355-6.4.2-029"
  "REQ-37355-6.4.2-030"]
def Request.clean (r : Request) : Request :=
  { r with
    triggeredReporting := r.effectiveTriggered
    responseTime := r.effectiveResponseTimes.1
    responseTimeNb := r.effectiveResponseTimes.2
    horizontalAccuracyExt := r.effectiveExt.1
    verticalAccuracyExt := r.effectiveExt.2 }

/-- A cleaned request has nothing left to ignore: cleaning it again changes nothing. -/
theorem Request.clean_idem (r : Request) : r.clean.clean = r.clean := by
  obtain ⟨p, t, n, tr, h, v, he, ve⟩ := r
  cases p <;> cases t <;> cases n <;> cases h <;> cases v <;> rfl

/-! ## Response time (unit values) and early fix -/

/-- The unit of a response time. -/
inductive TimeUnit where
  | second
  | tenSeconds
  | tenMilliseconds
  deriving DecidableEq, Repr

/-- The methods for which the unit of ten milliseconds exists. -/
def supportsMilliseconds : Procedures.Method → Bool
  | .nrEcid | .nrDlTdoa | .nrDlAod | .nrMultiRtt => true
  | _ => false

/-- The unit that applies: ten milliseconds is ignored for other methods. -/
@[req "REQ-37355-6.4.2-023"]
def effectiveUnit (m : Procedures.Method) : TimeUnit → TimeUnit
  | .tenMilliseconds => if supportsMilliseconds m then .tenMilliseconds else .second
  | u => u

/-- The response time in milliseconds. -/
def timeMs (u : TimeUnit) (value : Nat) : Nat :=
  match u with
  | .second => value * 1000
  | .tenSeconds => value * 10000
  | .tenMilliseconds => value * 10

/-- The early fix time counts only when it is below the final time. -/
@[req "REQ-37355-6.4.2-022" "REQ-37355-6.4.2-028"]
def effectiveEarlyFix (time : Nat) (early : Option Nat) : Option Nat :=
  early.filter (· < time)

/-- A server sets the early fix below the final time, or leaves it out. -/
@[req "REQ-37355-6.4.2-021" "REQ-37355-6.4.2-027"]
def serverEarlyFix (time : Nat) (wanted : Nat) : Option Nat :=
  if wanted < time then some wanted else none

theorem effectiveEarlyFix_server (time wanted : Nat) :
    effectiveEarlyFix time (serverEarlyFix time wanted) = serverEarlyFix time wanted := by
  unfold serverEarlyFix effectiveEarlyFix
  split <;> simp [*]

/-- The reports of a request with an early fix: the early one if information is available in time,
then the final one. -/
@[req "REQ-37355-6.4.2-019" "REQ-37355-6.4.2-025"]
def reportTimes (time : Nat) (early : Option Nat) (availableEarly : Bool) : List Nat :=
  match effectiveEarlyFix time early with
  | some e => if availableEarly then [e, time] else [time]
  | none => [time]

/-- Without early information no early report is sent. -/
@[req "REQ-37355-6.4.2-020" "REQ-37355-6.4.2-026"]
theorem no_early_report (time : Nat) (early : Option Nat) :
    reportTimes time early false = [time] := by
  unfold reportTimes
  split <;> simp

/-! ## QoS -/

/-- A QoS requirement: whether it is the response time, and whether the target meets it. -/
structure Requirement where
  isTime : Bool
  met : Bool
  deriving DecidableEq, Repr

/-- A response is acceptable when the response time is met; other requirements may be missed if
they cannot be attained. -/
@[req "REQ-37355-6.4.2-031" "REQ-37355-6.4.2-032"]
def acceptable (reqs : List Requirement) : Bool := reqs.all fun r => !r.isTime || r.met

theorem acceptable_time_met (reqs : List Requirement) (h : acceptable reqs = true)
    (r : Requirement) (hr : r ∈ reqs) (ht : r.isTime = true) : r.met = true := by
  have := List.all_eq_true.1 h r hr
  simpa [ht] using this

/-- The capabilities a device must have, depending on its access and high accuracy GNSS. -/
structure QosSupport where
  responseTimeNb : Bool
  haExtensions : Bool
  unitNb : Bool
  deriving DecidableEq, Repr

@[req "REQ-37355-6.4.2-033" "REQ-37355-6.4.2-034" "REQ-37355-6.4.2-035"]
def requiredSupport (nbIot haGnss : Bool) : QosSupport := ⟨nbIot, haGnss, nbIot && haGnss⟩

/-! ## Estimate types, message size and location errors -/

/-- The kinds of estimate (or velocity) a target may return are those the server listed. -/
@[req "REQ-37355-6.4.2-036" "REQ-37355-6.4.2-037"]
def allowedEstimates {α : Type} [DecidableEq α] (listed have_ : List α) : List α :=
  have_.filter listed.contains

/-- The amount of information returned stays within the measurement limit. -/
@[req "REQ-37355-6.4.2-038"]
def limited {α : Type} (limit : Option Nat) (items : List α) : List α :=
  match limit with
  | some n => items.take n
  | none => items

theorem limited_length {α : Type} (n : Nat) (items : List α) :
    (limited (some n) items).length ≤ n := by
  simp [limited, Nat.min_le_left]

/-- The content of a location information message. -/
structure Report where
  estimate : Bool := false
  measurements : Bool := false
  errorCause : Option String := none
  earlyFix : Bool := false
  segmentation : Bool := false
  deriving Repr, DecidableEq

/-- An error is reported exactly when neither an estimate nor measurements are included. -/
@[req "REQ-37355-6.4.2-041"]
def Report.withError (r : Report) (cause : String) : Report :=
  { r with errorCause := if !r.estimate && !r.measurements then some cause else none }

theorem Report.withError_iff (r : Report) (c : String) :
    (r.withError c).errorCause.isSome = (!r.estimate && !r.measurements) := by
  unfold Report.withError
  cases r.estimate <;> cases r.measurements <;> rfl

/-- The cause for a periodic report with nothing to report. -/
@[req "REQ-37355-6.4.2-042"]
def periodicFailureCause (periodic available : Bool) : Option String :=
  if periodic && !available then some "periodicLocationMeasurementsNotAvailable" else none

/-- The values of the early fix report: one message holding everything, or one of several. -/
inductive EarlyFixReport where
  | noMoreMessages
  | moreMessagesOnTheWay
  deriving DecidableEq, Repr

/-- The early fix report of each message of an early answer: present on every message, the last
saying that no more follow. -/
@[req "REQ-37355-6.4.2-044" "REQ-37355-6.4.2-049" "REQ-37355-6.4.2-050"]
def earlyFixValues : Nat → List EarlyFixReport
  | 0 => []
  | 1 => [.noMoreMessages]
  | n + 2 => .moreMessagesOnTheWay :: earlyFixValues (n + 1)

theorem earlyFixValues_length : ∀ n, (earlyFixValues n).length = n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by simp [earlyFixValues, earlyFixValues_length (n + 1)]

/-- The early fix report is included exactly in early answers, and then the segmentation
information is not. -/
@[req "REQ-37355-6.4.2-043" "REQ-37355-6.4.2-045"]
def Report.markEarly (r : Report) (early : Bool) : Report :=
  { r with earlyFix := early, segmentation := r.segmentation && !early }

@[req "REQ-37355-6.4.2-045"]
theorem Report.markEarly_no_segmentation (r : Report) :
    (r.markEarly true).earlyFix = true ∧ (r.markEarly true).segmentation = false := by
  simp [Report.markEarly]

/-- A UTC time of the form YYMMDDhhmmssZ. -/
def isUtcTime (s : String) : Bool :=
  s.length == 13 && (s.toList.take 12).all Char.isDigit && s.toList.getLast? == some 'Z'

/-- Writes a UTC time in the form YYMMDDhhmmssZ from its two-digit fields. -/
@[req "REQ-37355-6.4.2-046"]
def utcTime (yy mm dd h mi s : Fin 100) : String :=
  String.ofList (([yy, mm, dd, h, mi, s].flatMap fun x =>
    [Nat.digitChar (x.val / 10), Nat.digitChar (x.val % 10)]) ++ ['Z'])

#guard isUtcTime (utcTime 26 12 22 23 36 1)

/-- Why a procedure is aborted. -/
inductive AbortCause where
  | undefined
  | stopPeriodicReporting
  | targetDeviceAbort
  | networkAbort
  | stopPeriodicAssistanceDataDelivery
  deriving DecidableEq, Repr

/-- What the sender of an abort wants to stop. -/
inductive StopWhat where
  | reporting
  | assistanceData
  deriving DecidableEq, Repr

/-- The cause used to stop ongoing periodic reporting or periodic assistance data delivery. -/
@[req "REQ-37355-6.4.2-047" "REQ-37355-6.4.2-048"]
def stopCause : StopWhat → AbortCause
  | .reporting => .stopPeriodicReporting
  | .assistanceData => .stopPeriodicAssistanceDataDelivery

end FiveGLean.TS37355.Common
