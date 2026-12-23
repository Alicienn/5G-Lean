/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.6.5.3: content of the UE information reports

The RACH report, the logged measurement report with its availability flags and
the NB-IoT ANR report. Which reports are sent, and on which SRB, is in `UeInformation.lean`.
-/

namespace FiveGLean.TS36331.UeInfoContents

/-- What MAC recorded on the last successful random access. -/
structure Rach where
  preambles : Nat
  contentionFailed : Bool
  initialCeLevel : Nat
  nrsrpLevel : Nat
  edtPrach : Bool
  edtFallback : Bool
  deriving Repr, DecidableEq

/-- `rach-Report`; the level and fallback fields depend on the kind of UE. -/
structure RachReport where
  numberOfPreambles : Nat
  contentionDetected : Bool
  initialCel : Option Nat
  initialNrsrp : Option Nat
  edtFallback : Option Bool
  deriving Repr, DecidableEq

/-- Build the RACH report. -/
@[req "REQ-36331-5.6.5.3-002" "REQ-36331-5.6.5.3-003" "REQ-36331-5.6.5.3-004"
  "REQ-36331-5.6.5.3-005"]
def rachReport (ce nbIot : Bool) (r : Rach) : RachReport :=
  { numberOfPreambles := r.preambles
    contentionDetected := r.contentionFailed
    initialCel := if ce then some r.initialCeLevel else none
    initialNrsrp := if nbIot then some r.nrsrpLevel else none
    edtFallback := if ce || nbIot then some (r.edtPrach && r.edtFallback) else none }

/-- The NB-IoT level and the EDT fallback indication. -/
@[req "REQ-36331-5.6.5.3-006" "REQ-36331-5.6.5.3-007" "REQ-36331-5.6.5.3-008"]
theorem rach_edt (ce nbIot : Bool) (r : Rach) :
    (rachReport ce nbIot r).edtFallback = some true →
      r.edtPrach = true ∧ r.edtFallback = true := by
  cases ce <;> cases nbIot <;> simp [rachReport]

/-- An NB-IoT report forgets the re-establishment cell when it is the selected
one, and records the time since the failure. -/
@[req "REQ-36331-5.6.5.3-009" "REQ-36331-5.6.5.3-010" "REQ-36331-5.6.5.3-011"]
def rlfReport (nbIot : Bool) (selectedCell : Nat) (reestCell : Option Nat) (elapsed : Nat) :
    Option Nat × Nat :=
  (if nbIot && reestCell = some selectedCell then none else reestCell, elapsed)

/-- One logged measurement entry and the extra results it carries. -/
structure LogEntry where
  id : Nat
  bt : Bool := false
  wlan : Bool := false
  deriving Repr, DecidableEq

/-- The part of the log that is sent, oldest first, and the flags that say
what remains. -/
structure LogReport where
  entries : List LogEntry
  moreAvailable : Bool
  moreBt : Bool
  moreWlan : Bool
  deriving Repr, DecidableEq

/-- Send the oldest `room` entries. -/
@[req "REQ-36331-5.6.5.3-020" "REQ-36331-5.6.5.3-021" "REQ-36331-5.6.5.3-022"
  "REQ-36331-5.6.5.3-023"]
def logReport (log : List LogEntry) (room : Nat) : LogReport :=
  let rest := log.drop room
  ⟨log.take room, !rest.isEmpty, rest.any (·.bt), rest.any (·.wlan)⟩

/-- Nothing is lost between the sent and the remaining entries. -/
theorem logReport_partition (log : List LogEntry) (room : Nat) :
    (logReport log room).entries ++ log.drop room = log := by
  simp [logReport]

/-- The stored log configuration copied into the report. -/
structure LogHeader where
  absoluteTime : Nat
  traceReference : Nat
  traceSession : Nat
  tceId : Nat
  deriving Repr, DecidableEq

/-- A report exists only when there is an entry; it carries the header. -/
@[req "REQ-36331-5.6.5.3-016" "REQ-36331-5.6.5.3-017" "REQ-36331-5.6.5.3-018"
  "REQ-36331-5.6.5.3-019"]
def logWithHeader (h : LogHeader) (log : List LogEntry) (room : Nat) :
    Option (LogHeader × LogReport) :=
  if log.isEmpty then none else some (h, logReport log room)

/-- The NB-IoT ANR measurement report. -/
structure Anr where
  servCell : Nat
  servResult : Int
  relativeTime : Nat
  results : List Int
  deriving Repr, DecidableEq

/-- `servCellIdentity` is included only when the PCell changed. -/
@[req "REQ-36331-5.6.5.3-032" "REQ-36331-5.6.5.3-033" "REQ-36331-5.6.5.3-034"
  "REQ-36331-5.6.5.3-035"]
def anrReport (pcell : Nat) (a : Anr) : Option Nat × Int × Nat × List Int :=
  (if pcell = a.servCell then none else some a.servCell, a.servResult, a.relativeTime,
    a.results)

/-- An RA report entry of TS 38.331: its cell. -/
structure RaEntry where
  cell : Nat
  deriving Repr, DecidableEq

/-- All stored RA reports go in the list, each cell identity listed once. -/
@[req "REQ-36331-5.6.5.3-037" "REQ-36331-5.6.5.3-038"]
def rachListNr (reports : List RaEntry) : List RaEntry × List Nat :=
  (reports, reports.foldl (fun ids r => if ids.contains r.cell then ids else ids ++ [r.cell]) [])

end FiveGLean.TS36331.UeInfoContents
