/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.5.4.1: periodical, interference and special reports

When an entry appears in `VarMeasReportList` outside the event machinery, when
its first report goes, and what the CLI events, the periodical timer and the
CGI, SFTD and SCell activation reports do.
-/

namespace FiveGLean.TS38331.MeasTriggerRest

open FiveGLean.Spec

structure Entry where
  sent : Nat := 0
  triggered : List Nat := []
  deriving Repr, DecidableEq

structure Result where
  entry : Option Entry
  report : Bool := false
  stopPeriodical : Bool := false
  deriving Repr, DecidableEq

/-! ## Periodical and first reports -/

/-- Creating an entry starts its report count at zero. -/
@[req "REQ-38331-5.5.4.1-069" "REQ-38331-5.5.4.1-070" "REQ-38331-5.5.4.1-076"
  "REQ-38331-5.5.4.1-077"]
def newEntry (triggered : List Nat := []) : Entry := { sent := 0, triggered }

inductive FirstReport where
  | afterRssiDuration
  | firstDrbResult
  | spCellAvailable
  | spCellAndStrongestAvailable
  | spCellAndCbrAvailable
  | anyCliResource
  | immediately
  deriving Repr, DecidableEq

structure Periodical where
  rssi : Bool := false
  ulDelay : Bool := false
  ulExcessDelay : Bool := false
  reportAmount : Nat := 1
  deriving Repr, DecidableEq

/-- With `reportAmount` above 1 the first report waits for the SpCell (or the
serving relay); a single report waits for the strongest cell or relay too. -/
@[req "REQ-38331-5.5.4.1-074" "REQ-38331-5.5.4.1-075"]
def amountReport (reportAmount : Nat) : FirstReport :=
  if 1 < reportAmount then .spCellAvailable else .spCellAndStrongestAvailable

/-- What the first periodical report waits for. -/
@[req "REQ-38331-5.5.4.1-071" "REQ-38331-5.5.4.1-072" "REQ-38331-5.5.4.1-073"]
def firstReport (p : Periodical) : FirstReport :=
  if p.rssi then .afterRssiDuration
  else if p.ulDelay || p.ulExcessDelay then .firstDrbResult
  else amountReport p.reportAmount

/-- A periodical sidelink configuration: an entry once a first result is
available, reported with the SpCell and CBR results. -/
@[req "REQ-38331-5.5.4.1-078" "REQ-38331-5.5.4.1-079" "REQ-38331-5.5.4.1-080"]
def sidelinkPeriodical (resultAvailable : Bool) : Option (Entry × FirstReport) :=
  if resultAvailable then some (newEntry, .spCellAndCbrAvailable) else none

/-- `cli-Periodical`: the first report goes with the first CLI resource. -/
@[req "REQ-38331-5.5.4.1-090" "REQ-38331-5.5.4.1-091" "REQ-38331-5.5.4.1-092"]
def cliPeriodical (resultAvailable : Bool) : Option (Entry × FirstReport) :=
  if resultAvailable then some (newEntry, .anyCliResource) else none

/-- `rxTxPeriodical`: reported at once. -/
@[req "REQ-38331-5.5.4.1-093" "REQ-38331-5.5.4.1-094" "REQ-38331-5.5.4.1-095"]
def rxTxPeriodical (resultAvailable : Bool) : Option (Entry × FirstReport) :=
  if resultAvailable then some (newEntry, .immediately) else none

/-! ## CLI events -/

/-- A resource meeting the entry condition joins the list and reports. -/
@[req "REQ-38331-5.5.4.1-081" "REQ-38331-5.5.4.1-082" "REQ-38331-5.5.4.1-083"
  "REQ-38331-5.5.4.1-084"]
def cliEnter (e : Option Entry) (entering : List Nat) : Result :=
  match e with
  | none =>
    if entering.isEmpty then { entry := none }
    else { entry := some (newEntry entering), report := true }
  | some old =>
    let new := entering.filter fun r => !old.triggered.contains r
    if new.isEmpty then { entry := some old }
    else { entry := some (newEntry (old.triggered ++ new)), report := true }

/-- Leaving resources drop out; the entry goes with the last one. -/
@[req "REQ-38331-5.5.4.1-085" "REQ-38331-5.5.4.1-086" "REQ-38331-5.5.4.1-087"
  "REQ-38331-5.5.4.1-088"]
def cliLeave (e : Entry) (leaving : List Nat) (reportOnLeave : Bool) : Result :=
  if leaving.any e.triggered.contains then
    let rest := e.triggered.filter fun r => !leaving.contains r
    if rest.isEmpty then { entry := none, report := reportOnLeave, stopPeriodical := true }
    else { entry := some { e with triggered := rest }, report := reportOnLeave }
  else { entry := some e }

/-- A list that becomes empty removes the entry and stops its periodical
timer. -/
@[req "REQ-38331-5.5.4.1-089"]
theorem emptied_list_stops_timer (e : Entry) (leaving : List Nat) (b : Bool)
    (h : (cliLeave e leaving b).entry = none) : (cliLeave e leaving b).stopPeriodical = true := by
  unfold cliLeave at h ⊢
  split at h
  · dsimp only at h ⊢
    split at h
    · next hr => simp_all
    · simp at h
  · simp at h

theorem entering_again_is_silent (e : Entry) (l : List Nat) (h : ∀ r ∈ l, r ∈ e.triggered) :
    (cliEnter (some e) l).report = false := by
  have k : (l.filter fun r => !e.triggered.contains r) = [] := by
    refine List.filter_eq_nil_iff.mpr fun r hr => ?_
    simp [h r hr]
  simp only [cliEnter, k, List.isEmpty_nil, ite_true]

/-! ## Periodical timer expiry -/

inductive Expiry where
  /-- The best cell is unchanged: only count, and restart while reports
  remain. -/
  | silent (sent : Nat) (restart : Bool)
  | report
  deriving Repr, DecidableEq

structure BestCell where
  /-- `reportOnBestCellChange`, n1 or n2. -/
  n : Option Nat := none
  triggered : List Nat := []
  reported : List Nat := []
  deriving Repr, DecidableEq

def unchanged (b : BestCell) : Bool :=
  match b.n with
  | some 1 => b.triggered.head? == b.reported.head?
  | some 2 =>
    if b.triggered.length ≤ 1 then b.triggered.head? == b.reported.head?
    else b.triggered.take 2 == b.reported.take 2
  | _ => false

@[req "REQ-38331-5.5.4.1-096" "REQ-38331-5.5.4.1-097" "REQ-38331-5.5.4.1-098"
  "REQ-38331-5.5.4.1-099"]
def onExpiry (b : BestCell) (sent amount : Nat) : Expiry :=
  if unchanged b then .silent (sent + 1) (decide (sent + 1 < amount)) else .report

theorem without_best_cell_option_reports (t r : List Nat) (s a : Nat) :
    onExpiry { triggered := t, reported := r } s a = .report := rfl

/-! ## SFTD, CGI and SCell activation -/

inductive SftdOut where
  | stopT322
  | report
  deriving Repr, DecidableEq

/-- NR SFTD: with `drx-SFTD-NeighMeas` the report waits for every requested
pair and stops T322; without it the report also goes at the maximal measurement
delay. -/
@[req "REQ-38331-5.5.4.1-100" "REQ-38331-5.5.4.1-101" "REQ-38331-5.5.4.1-102"]
def sftdNr (drxNeighbourMeas allPairs maxDelayReached : Bool) : List SftdOut :=
  if drxNeighbourMeas then (if allPairs then [.stopT322, .report] else [])
  else if allPairs || maxDelayReached then [.report] else []

/-- E-UTRA SFTD: the pair of PCell and E-UTRA PSCell. -/
@[req "REQ-38331-5.5.4.1-103"]
def sftdEutra (available maxDelayReached : Bool) : List SftdOut :=
  if available || maxDelayReached then [.report] else []

structure CgiOutcome where
  result : Result
  stopT321 : Bool
  deriving Repr, DecidableEq

/-- `SIB1` acquired, or the cell is not transmitting it. -/
@[req "REQ-38331-5.5.4.1-104" "REQ-38331-5.5.4.1-105" "REQ-38331-5.5.4.1-106"
  "REQ-38331-5.5.4.1-107"]
def cgiAcquired (sib1OrAbsent : Bool) : CgiOutcome :=
  if sib1OrAbsent then ⟨{ entry := some newEntry, report := true }, true⟩
  else ⟨{ entry := none }, false⟩

/-- On expiry of T321 the identity gets a new entry and is reported. -/
@[req "REQ-38331-5.5.4.1-108" "REQ-38331-5.5.4.1-109" "REQ-38331-5.5.4.1-110"]
def t321Expired (reportList : List (Nat × Entry)) (measId : Nat) :
    List (Nat × Entry) × Bool :=
  ((measId, newEntry) :: reportList.filter (·.1 != measId), true)

@[req "REQ-38331-5.5.4.1-111"]
def t322Expired (e : Entry) : Result := { entry := some e, report := true }

theorem cgi_always_answered (b : Bool) (h : b = false) (l : List (Nat × Entry)) (m : Nat) :
    (cgiAcquired b).result.report = false ∧ (t321Expired l m).2 = true := by
  simp [cgiAcquired, t321Expired, h]

/-! ## Examples -/

#guard firstReport { reportAmount := 4 } = .spCellAvailable
#guard firstReport {} = .spCellAndStrongestAvailable
#guard (cliEnter none [3]).report = true
#guard onExpiry { n := some 1, triggered := [4, 5], reported := [4] } 0 2 = .silent 1 true
#guard (cliLeave { triggered := [1, 2] } [1] false).entry = some { triggered := [2] }

end FiveGLean.TS38331.MeasTriggerRest
