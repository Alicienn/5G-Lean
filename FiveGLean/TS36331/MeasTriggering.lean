/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.5.4.1: the remaining report triggering cases

The same entry and leaving life applies to cells, CSI-RS resources and sidelink
resource pools, so it is modelled once over a list of identities, with the
ordered actions. The D1, D2, H1 and H2 events, the first reports of a
configuration and the CGI cases follow. The reporting state of one measurement
identity with its periodical timer is in `MeasReport.lean`, the applicable
cells in `MeasApplicability.lean`.
-/

namespace FiveGLean.TS36331.MeasTriggering

/-- The ordered actions of one step. -/
inductive Action
  | createEntry
  | resetCount
  | add (ids : List Nat)
  | startT312
  | report
  | remove (ids : List Nat)
  | removeEntry
  | stopPeriodic
  | stopT321
  deriving Repr, DecidableEq

/-- The triggered list of one measurement identity: `none` is no entry. -/
abbrev Triggered := Option (List Nat)

/-- Items fulfilling the entering condition: a first one creates the entry, a
new one adds to it; both reset the count and report. -/
@[req "REQ-36331-5.5.4.1-041" "REQ-36331-5.5.4.1-042" "REQ-36331-5.5.4.1-043"
  "REQ-36331-5.5.4.1-044"]
def enter (t312 : Bool) (s : Triggered) (ids : List Nat) : Triggered × List Action :=
  let old := s.getD []
  let new := ids.filter fun x => !old.contains x
  if new.isEmpty then (s, [])
  else
    (some (old ++ new),
      (if s.isNone then [.createEntry] else []) ++ [.resetCount, .add new] ++
        (if t312 then [.startT312] else []) ++ [.report])

/-- A first cell, pool or resource creates the entry and reports. -/
@[req "REQ-36331-5.5.4.1-052" "REQ-36331-5.5.4.1-053" "REQ-36331-5.5.4.1-054"
  "REQ-36331-5.5.4.1-055"]
theorem first_entry (t : Bool) (ids : List Nat) (h : ids ≠ []) :
    enter t none ids =
      (some ids, [.createEntry, .resetCount, .add ids] ++ (if t then [.startT312] else []) ++
        [.report]) := by
  cases ids with
  | nil => exact absurd rfl h
  | cons a l => simp [enter]

/-- New items of an existing entry are added, the count reset and a report sent. -/
@[req "REQ-36331-5.5.4.1-045" "REQ-36331-5.5.4.1-046" "REQ-36331-5.5.4.1-047"]
theorem enter_more (t : Bool) (l ids : List Nat)
    (h : (ids.filter fun x => !l.contains x) ≠ []) :
    enter t (some l) ids =
      (some (l ++ ids.filter fun x => !l.contains x),
        [.resetCount, .add (ids.filter fun x => !l.contains x)] ++
          (if t then [.startT312] else []) ++ [.report]) := by
  unfold enter
  simp only [Option.getD_some, List.isEmpty_iff, ite_eq_right h]
  simp

/-- New pools of an existing entry are added and reported, without a new entry
and without T312. -/
@[req "REQ-36331-5.5.4.1-056" "REQ-36331-5.5.4.1-057" "REQ-36331-5.5.4.1-058"]
theorem enter_new (l ids : List Nat) (h : (ids.filter fun x => !l.contains x) ≠ []) :
    enter false (some l) ids =
      (some (l ++ ids.filter fun x => !l.contains x),
        [.resetCount, .add (ids.filter fun x => !l.contains x), .report]) := by
  simpa using enter_more false l ids h

/-- A repeated item changes nothing. -/
theorem enter_known (t : Bool) (l ids : List Nat) (h : ∀ x ∈ ids, x ∈ l) :
    enter t (some l) ids = (some l, []) := by
  have e : (ids.filter fun x => !l.contains x) = [] := by
    simpa [List.filter_eq_nil_iff] using h
  unfold enter
  simp only [Option.getD_some, e, List.isEmpty_nil, ite_true]

/-- Items fulfilling the leaving condition leave the list, are reported when
configured, and the empty entry is removed with its periodical timer. -/
@[req "REQ-36331-5.5.4.1-048" "REQ-36331-5.5.4.1-049" "REQ-36331-5.5.4.1-050"
  "REQ-36331-5.5.4.1-051"]
def leave (reportOnLeave : Bool) (s : Triggered) (ids : List Nat) : Triggered × List Action :=
  match s with
  | none => (s, [])
  | some l =>
    if !(ids.any l.contains) then (s, [])
    else
      let rest := l.filter fun x => !ids.contains x
      (if rest.isEmpty then none else some rest,
        .remove ids :: (if reportOnLeave then [.report] else []) ++
          (if rest.isEmpty then [.removeEntry, .stopPeriodic] else []))

/-- After leaving none of the leaving items remains. -/
@[req "REQ-36331-5.5.4.1-059"]
theorem leave_removed (r : Bool) (l ids rest : List Nat) (h : (leave r (some l) ids).1 = some rest)
    (ha : ids.any l.contains = true) : ∀ x ∈ ids, x ∉ rest := by
  simp only [leave, ha, Bool.not_true, Bool.false_eq_true, ite_false] at h
  split at h
  · cases h
  · cases h
    intro x hx hm
    simp [List.mem_filter, hx] at hm

/-- Once every listed item has left, the entry is removed and its periodical
timer stopped. -/
@[req "REQ-36331-5.5.4.1-060" "REQ-36331-5.5.4.1-061"]
theorem leave_all (r : Bool) (l ids : List Nat) (h : l ≠ []) (all : ∀ x ∈ l, x ∈ ids) :
    (leave r (some l) ids).1 = none ∧ .removeEntry ∈ (leave r (some l) ids).2 ∧
      .stopPeriodic ∈ (leave r (some l) ids).2 := by
  have ha : ids.any l.contains = true := by
    cases l with
    | nil => exact absurd rfl h
    | cons a t => exact List.any_eq_true.mpr ⟨a, all a List.mem_cons_self, by simp⟩
  have e : (l.filter fun x => !ids.contains x) = [] := by
    simpa [List.filter_eq_nil_iff] using all
  unfold leave
  simp only [ha, e, Bool.not_true, Bool.false_eq_true, ite_false, List.isEmpty_nil, ite_true]
  simp

/-- D1, D2, H1 and H2 have no cell list: the entry itself is the state. -/
@[req "REQ-36331-5.5.4.1-062" "REQ-36331-5.5.4.1-063" "REQ-36331-5.5.4.1-064"]
def heightEnter (hasEntry : Bool) : Bool × List Action :=
  if hasEntry then (true, []) else (true, [.createEntry, .resetCount, .report])

@[req "REQ-36331-5.5.4.1-065" "REQ-36331-5.5.4.1-066" "REQ-36331-5.5.4.1-067"]
def heightLeave (distanceEvent reportOnLeave : Bool) : Bool × List Action :=
  (false, (if distanceEvent && reportOnLeave then [.report] else []) ++
    [.removeEntry, .stopPeriodic])

/-- Only the distance events report when leaving. -/
theorem height_events_silent (r : Bool) : .report ∉ (heightLeave false r).2 := by
  simp [heightLeave]

/-- A first RSSI or channel occupancy result creates the entry and reports. -/
@[req "REQ-36331-5.5.4.1-068" "REQ-36331-5.5.4.1-069" "REQ-36331-5.5.4.1-070"
  "REQ-36331-5.5.4.1-071"]
def rssiFirst (configured available : Bool) : List Action :=
  if configured && available then [.createEntry, .resetCount, .report] else []

@[req "REQ-36331-5.5.4.1-073"]
theorem rssi_reports (c a : Bool) : .report ∈ rssiFirst c a ↔ c = true ∧ a = true := by
  cases c <;> cases a <;> simp [rssiFirst]

/-- The purpose of a configuration with a periodical or CGI first report. -/
inductive Purpose
  | strongestCells
  | strongestCellsForSon
  | location
  | sidelink
  | sensing
  | cgi
  deriving Repr, DecidableEq

/-- What the first report waits for. -/
inductive Need
  | firstDelayResult
  | pcellAndWlans
  | pcell
  /-- PCell with the strongest cell, or the requested SSTD or SFTD pair. -/
  | pcellAndStrongest
  | pcellAndLocation
  | pcellAndCbr
  | pcellAndSensing
  | strongestCells
  deriving Repr, DecidableEq

structure First where
  purpose : Purpose
  strongestCsiRs : Bool
  periodical : Bool
  /-- `ul-DelayConfig` or `ul-DelayValueConfig` is included. -/
  ulDelay : Bool
  wlanObject : Bool
  amountOne : Bool
  deriving Repr, DecidableEq

/-- A location, sidelink or sensing report waits for its second result. -/
@[req "REQ-36331-5.5.4.1-081" "REQ-36331-5.5.4.1-082" "REQ-36331-5.5.4.1-083"]
def pairNeed : Purpose → Option Need
  | .location => some .pcellAndLocation
  | .sidelink => some .pcellAndCbr
  | .sensing => some .pcellAndSensing
  | _ => none

/-- When the first report of a `purpose` configuration is sent. -/
@[req "REQ-36331-5.5.4.1-076" "REQ-36331-5.5.4.1-078" "REQ-36331-5.5.4.1-079"
  "REQ-36331-5.5.4.1-084"]
def need (f : First) : Option Need :=
  match f.purpose with
  | .location | .sidelink | .sensing => pairNeed f.purpose
  | .strongestCells =>
    if f.strongestCsiRs then some .strongestCells
    else if f.periodical && f.ulDelay then some .firstDelayResult
    else if f.wlanObject then some .pcellAndWlans
    else if f.amountOne then some .pcellAndStrongest
    else some .pcell
  | .strongestCellsForSon => some .strongestCells
  | .cgi => none

/-- With `ul-DelayValueConfig` the first report follows the first result of the
DRB it names. -/
inductive DelayWait
  | firstResultOfDrb (drb : Nat)
  deriving Repr, DecidableEq

@[req "REQ-36331-5.5.4.1-077"]
def delayValueWait (f : First) (drb : Option Nat) : Option DelayWait :=
  if f.purpose == .strongestCells && !f.strongestCsiRs && f.periodical then
    drb.map .firstResultOfDrb
  else none

/-- One report waits for the strongest cell too, more reports do not. -/
@[req "REQ-36331-5.5.4.1-080"]
theorem amount_one (f : First) (h : f.purpose = .strongestCells) (h1 : f.strongestCsiRs = false)
    (h2 : (f.periodical && f.ulDelay) = false) (h3 : f.wlanObject = false) :
    need f = some (if f.amountOne then .pcellAndStrongest else .pcell) := by
  cases ha : f.amountOne <;> simp [need, h, h1, h2, h3, ha]

/-- A first measurement result creates the entry; the report is sent once what
the purpose waits for is available. -/
@[req "REQ-36331-5.5.4.1-074" "REQ-36331-5.5.4.1-075"]
def firstReport (f : First) (measured : Bool) (available : Need → Bool) : List Action :=
  match need f with
  | some n =>
    if measured then [.createEntry, .resetCount] ++ (if available n then [.report] else [])
    else []
  | none => []

/-- The CGI report: the fields are acquired, the cell has no SIB1, or T321
expired. -/
inductive CgiEvent
  | acquired
  | noSib1
  | t321Expiry
  deriving Repr, DecidableEq

/-- T321 is stopped only while it still runs. -/
@[req "REQ-36331-5.5.4.1-086" "REQ-36331-5.5.4.1-087" "REQ-36331-5.5.4.1-088"
  "REQ-36331-5.5.4.1-089"]
def cgi : CgiEvent → List Action
  | .t321Expiry => [.createEntry, .resetCount, .report]
  | _ => [.createEntry, .resetCount, .stopT321, .report]

@[req "REQ-36331-5.5.4.1-090" "REQ-36331-5.5.4.1-092"]
theorem cgi_reports (e : CgiEvent) : .report ∈ cgi e ∧ .createEntry ∈ cgi e := by
  cases e <;> simp [cgi]

end FiveGLean.TS36331.MeasTriggering
