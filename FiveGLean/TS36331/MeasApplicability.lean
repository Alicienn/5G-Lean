/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.5.4.1: applicable cells and the report triggers

Which neighbours a measurement identity considers, the alternative time to
trigger, T312, `numberOfTriggeringCells`, and what a periodical report waits
for. The triggered cell list itself is in `MeasReport.lean`.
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

/-- Is the target applicable to an E-UTRA measurement identity? -/
@[req "REQ-36331-5.5.4.1-002" "REQ-36331-5.5.4.1-003" "REQ-36331-5.5.4.1-004"
  "REQ-36331-5.5.4.1-005"]
def applicable (k : Kind) (l : Lists) : Target → Bool
  | .neighbour c =>
    match k with
    | .strongestCellsForSon => true
    | .cgi t => c == t
    | .cells => if l.useAllowed then l.allowed.contains c else !l.excluded.contains c
    | _ => false
  | .pcell => k == .rxTxTimeDiff
  | .pscell => k == .sstd
  | .serving => k == .servingOnly
  | .csiRsResource r => k == .csiRs && l.csiRs.contains r
  | .rmtcResource => k == .rssi

/-- Serving cell events consider only the serving cell. -/
@[req "REQ-36331-5.5.4.1-006"]
theorem serving_only (l : Lists) (c : Nat) :
    applicable .servingOnly l (.neighbour c) = false ∧
      applicable .servingOnly l .serving = true := by
  exact ⟨rfl, rfl⟩

/-- CSI-RS identities are those configured; the RSSI resource is the one of the
timing configuration. -/
@[req "REQ-36331-5.5.4.1-007" "REQ-36331-5.5.4.1-008"]
theorem resources (l : Lists) (r : Nat) :
    applicable .csiRs l (.csiRsResource r) = l.csiRs.contains r ∧
      applicable .rssi l .rmtcResource = true := by
  exact ⟨by simp [applicable], rfl⟩

/-- With the allowed list only listed cells count, otherwise all but the
excluded ones. -/
@[req "REQ-36331-5.5.4.1-009" "REQ-36331-5.5.4.1-010"]
theorem cell_lists (l : Lists) (c : Nat) :
    applicable .cells l (.neighbour c) =
      if l.useAllowed then l.allowed.contains c else !l.excluded.contains c := rfl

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
def startsT312 (supported useT312 t310Running t312Running : Bool) : Bool :=
  supported && useT312 && t310Running && !t312Running

theorem t312_not_restarted (a b c : Bool) : startsT312 a b c true = false := by
  simp [startsT312]

/-- With `numberOfTriggeringCells`, reports wait until enough cells triggered. -/
@[req "REQ-36331-5.5.4.1-032" "REQ-36331-5.5.4.1-034" "REQ-36331-5.5.4.1-035"
  "REQ-36331-5.5.4.1-036"]
def reportsNow (needed triggeredBefore added : Nat) : Bool :=
  decide (triggeredBefore < needed) && decide (needed ≤ triggeredBefore + added)

/-- Nothing is reported while too few cells have triggered. -/
theorem waits (n t a : Nat) (h : t + a < n) : reportsNow n t a = false := by
  have : ¬ n ≤ t + a := by omega
  simp [reportsNow, this]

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
  else ⟨false, entryExists && isDistanceEvent && reportOnLeave⟩

/-- What a periodical report without events waits for before it is sent. -/
inductive Awaits
  | firstDelayResult
  | wlanQuantities
  | pcellQuantity
  | pcellAndStrongest
  | location
  | cbr
  | sensing
  | strongestCells
  deriving Repr, DecidableEq

/-- The purpose and configuration of a periodical report. -/
inductive Purpose
  | strongestCells (ulDelay wlan : Bool)
  | location
  | sidelink
  | sensing
  deriving Repr, DecidableEq

/-- The quantity a first periodical report waits for. -/
@[req "REQ-36331-5.5.4.1-076" "REQ-36331-5.5.4.1-078" "REQ-36331-5.5.4.1-079"
  "REQ-36331-5.5.4.1-080"]
def awaits (amountAboveOne : Bool) : Purpose → Awaits
  | .strongestCells ulDelay wlan =>
    if ulDelay then .firstDelayResult else if wlan then .wlanQuantities
    else if amountAboveOne then .pcellQuantity else .pcellAndStrongest
  | .location => .location
  | .sidelink => .cbr
  | .sensing => .sensing

/-- Location, sidelink and sensing wait for their own result with the PCell. -/
@[req "REQ-36331-5.5.4.1-081" "REQ-36331-5.5.4.1-082" "REQ-36331-5.5.4.1-083"]
theorem awaits_extra (b : Bool) :
    awaits b .location = .location ∧ awaits b .sidelink = .cbr ∧
      awaits b .sensing = .sensing := ⟨rfl, rfl, rfl⟩

end FiveGLean.TS36331.MeasApplicability
