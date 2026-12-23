/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.5.4.1: applicable cells and the report triggers

Which neighbours a measurement identity considers, the alternative time to
trigger, T312, `numberOfTriggeringCells`. The triggered cell list itself is in
`MeasReport.lean`, the first periodical reports in `MeasTriggering.lean`.
-/

namespace FiveGLean.TS36331.MeasApplicability

/-- What a report configuration asks for, as far as applicability goes. -/
inductive Kind
  | strongestCellsForSon
  | cgi (target : Nat)
  | rxTxTimeDiff
  | sstd
  /-- Events A1 and A2. -/
  | servingOnly
  /-- C1, C2 or the strongest CSI-RS. -/
  | csiRs
  | rssi
  /-- Periodical or the other events. -/
  | cells
  deriving Repr, DecidableEq

/-- The object's lists. -/
structure Lists where
  useAllowed : Bool := false
  allowed : List Nat := []
  excluded : List Nat := []
  csiRs : List Nat := []
  deriving Repr, DecidableEq

/-- What a detected neighbour, the PCell, the PSCell, the serving cell, a CSI-RS
resource or the RSSI resource is. -/
inductive Target
  | neighbour (cell : Nat)
  | pcell
  | pscell
  | serving
  | csiRsResource (id : Nat)
  | rmtcResource
  deriving Repr, DecidableEq

/-- A neighbour for periodical reporting and the neighbour events: with
`useAllowedCellList` only the allowed cells count, otherwise all but the
excluded ones. -/
@[req "REQ-36331-5.5.4.1-009" "REQ-36331-5.5.4.1-010"]
def listed (l : Lists) (c : Nat) : Bool :=
  if l.useAllowed then l.allowed.contains c else !l.excluded.contains c

/-- A detected neighbour cell. -/
@[req "REQ-36331-5.5.4.1-002" "REQ-36331-5.5.4.1-003"]
def neighbourApplicable (k : Kind) (l : Lists) (c : Nat) : Bool :=
  match k with
  | .strongestCellsForSon => true
  | .cgi t => c == t
  | .cells => listed l c
  | _ => false

/-- The serving cells. -/
@[req "REQ-36331-5.5.4.1-004" "REQ-36331-5.5.4.1-005" "REQ-36331-5.5.4.1-006"]
def servingApplicable (k : Kind) : Target → Bool
  | .pcell => k == .rxTxTimeDiff
  | .pscell => k == .sstd
  | .serving => k == .servingOnly
  | _ => false

/-- CSI-RS and RSSI resources. -/
@[req "REQ-36331-5.5.4.1-007" "REQ-36331-5.5.4.1-008"]
def resourceApplicable (k : Kind) (l : Lists) : Target → Bool
  | .csiRsResource r => k == .csiRs && l.csiRs.contains r
  | .rmtcResource => k == .rssi
  | _ => false

/-- Is the target applicable to an E-UTRA measurement identity? -/
def applicable (k : Kind) (l : Lists) : Target → Bool
  | .neighbour c => neighbourApplicable k l c
  | .pcell => servingApplicable k .pcell
  | .pscell => servingApplicable k .pscell
  | .serving => servingApplicable k .serving
  | .csiRsResource r => resourceApplicable k l (.csiRsResource r)
  | .rmtcResource => resourceApplicable k l .rmtcResource

/-- Serving cell events consider only the serving cell. -/
theorem serving_only (l : Lists) (c : Nat) :
    applicable .servingOnly l (.neighbour c) = false ∧
      applicable .servingOnly l .serving = true := by
  exact ⟨rfl, rfl⟩

/-- CSI-RS identities are those configured; the RSSI resource is the one of the
timing configuration. -/
theorem resources (l : Lists) (r : Nat) :
    applicable .csiRs l (.csiRsResource r) = l.csiRs.contains r ∧
      applicable .rssi l .rmtcResource = true := by
  exact ⟨by simp [applicable, resourceApplicable], rfl⟩

/-- The time to trigger of a cell. -/
@[req "REQ-36331-5.5.4.1-011"]
def timeToTrigger (supportsAlternative : Bool) (alternative : Option Nat) (inAltList : Bool)
    (configured : Nat) : Nat :=
  match alternative with
  | some a => if supportsAlternative && inAltList then a else configured
  | none => configured

/-- UTRA and CDMA2000 use the cell list as an allow list; GERAN the permitted
colour codes; NR excludes listed cells, or with SFTD only the listed ones. -/
@[req "REQ-36331-5.5.4.1-012" "REQ-36331-5.5.4.1-013"]
def legacyApplicable (inList nccPermitted : Bool) (geran : Bool) : Bool :=
  if geran then nccPermitted else inList

/-- SFTD towards neighbour cells: the listed ones, or the up to 3 strongest not
excluded. -/
@[req "REQ-36331-5.5.4.1-016" "REQ-36331-5.5.4.1-017"]
def sftdCells (listed : Option (List Nat)) (excluded : List Nat) (strongest : List Nat) :
    List Nat :=
  match listed with
  | some l => strongest.filter l.contains
  | none => (strongest.filter fun c => !excluded.contains c).take 3

theorem sftd_at_most_three (ex s : List Nat) : (sftdCells none ex s).length ≤ 3 := by
  simp only [sftdCells, List.length_take]
  omega

/-- A serving cell of an NR frequency counts as a neighbour for B1 and B2. -/
@[req "REQ-36331-5.5.4.1-019" "REQ-36331-5.5.4.1-020"]
def nrNeighbour (eventB isServing excluded : Bool) : Bool :=
  if isServing then eventB else !excluded

/-- T312 starts when the event uses it, T310 runs and it is not running. -/
@[req "REQ-36331-5.5.4.1-026" "REQ-36331-5.5.4.1-030"]
def startsT312 (supported useT312 t310Running t312Running : Bool) (t312 : Nat) :
    Option Nat :=
  if supported && useT312 && t310Running && !t312Running then some t312 else none

theorem t312_not_restarted (a b c : Bool) (v : Nat) : startsT312 a b c true v = none := by
  simp [startsT312]

/-- The cells triggered list after an entering step, and whether it is reported. -/
structure Counted where
  list : Option (List Nat)
  report : Bool
  /-- The value that `numberOfReportsSent` is set to, if this step sets it. -/
  numberOfReportsSent : Option Nat
/-- One entering step with `numberOfTriggeringCells`: the first cell creates the
entry, new cells join the list, and the count of reports is reset and a report
sent when the list first reaches the needed number. -/
@[req "REQ-36331-5.5.4.1-032" "REQ-36331-5.5.4.1-034" "REQ-36331-5.5.4.1-035"
  "REQ-36331-5.5.4.1-036"]
def countedEnter (needed : Nat) (entry : Option (List Nat)) (cells : List Nat) : Counted :=
  if cells.isEmpty then ⟨entry, false, none⟩
  else
    let old := entry.getD []
    let new := old ++ cells.filter fun c => !old.contains c
    let reached := decide (old.length < needed) && decide (needed ≤ new.length)
    ⟨some new, reached, if reached then some 0 else none⟩

/-- Nothing is reported while too few cells have triggered. -/
theorem waits (n : Nat) (e : Option (List Nat)) (cells l : List Nat)
    (h : (countedEnter n e cells).list = some l) (hl : l.length < n) :
    (countedEnter n e cells).report = false := by
  unfold countedEnter at h ⊢
  cases hc : cells.isEmpty
  · simp only [hc, Bool.false_eq_true, ite_false, Option.some.injEq] at h ⊢
    rw [h]
    simp [show ¬ n ≤ l.length by omega]
  · simp

/-- Events D1, D2, H1 and H2 have no cell list: entering creates the entry and
reports, leaving removes it, with a report only for D1 and D2 on leave. -/
structure Positional where
  entry : Bool
  report : Bool
  deriving Repr, DecidableEq

/-- One entering or leaving condition. -/
@[req "REQ-36331-5.5.4.1-062" "REQ-36331-5.5.4.1-064" "REQ-36331-5.5.4.1-065"
  "REQ-36331-5.5.4.1-066"]
def positional (entryExists entering isDistanceEvent reportOnLeave : Bool) : Positional :=
  if entering then
    if entryExists then ⟨true, false⟩ else ⟨true, true⟩
  else ⟨false, isDistanceEvent && reportOnLeave⟩

end FiveGLean.TS36331.MeasApplicability
