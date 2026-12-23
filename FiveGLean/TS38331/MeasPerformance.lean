/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.5.3.1: SFTD, CLI and the evaluation that follows
-/

namespace FiveGLean.TS38331.MeasPerformance

open FiveGLean.Spec

inductive Cell where
  | eutraPsCell
  | nrPsCell
  | nrNeighbours
  deriving Repr, DecidableEq

inductive Task where
  | sftd (withCell : Cell) (idlePeriods : Bool)
  | rsrp (ofCell : Cell) (ssbBased : Bool)
  | cliResources
  | evaluateReporting
  deriving Repr, DecidableEq

structure Sftd where
  /-- SFTD towards the PSCell rather than neighbouring cells. -/
  pscell : Bool
  eutra : Bool := false
  rsrp : Bool := false
  /-- `drx-SFTD-NeighMeas`. -/
  idlePeriods : Bool := false
  /-- `numberOfReportsSent` of the `measId`. -/
  reportsSent : Nat := 0
  deriving Repr, DecidableEq

@[req "REQ-38331-5.5.3.1-054" "REQ-38331-5.5.3.1-055" "REQ-38331-5.5.3.1-056"
  "REQ-38331-5.5.3.1-057"]
def pscellTasks (s : Sftd) : List Task :=
  if s.eutra then
    .sftd .eutraPsCell false :: (if s.rsrp then [.rsrp .eutraPsCell false] else [])
  else .sftd .nrPsCell false :: (if s.rsrp then [.rsrp .nrPsCell true] else [])

@[req "REQ-38331-5.5.3.1-058" "REQ-38331-5.5.3.1-059" "REQ-38331-5.5.3.1-060"]
def neighbourTasks (s : Sftd) : List Task :=
  if s.eutra then []
  else .sftd .nrNeighbours s.idlePeriods :: (if s.rsrp then [.rsrp .nrNeighbours true] else [])

@[req "REQ-38331-5.5.3.1-061"]
def cliTasks (cli : Bool) : List Task := if cli then [.cliResources] else []

/-- Reporting criteria are evaluated except for conditional triggers. -/
@[req "REQ-38331-5.5.3.1-062"]
def tasks (s : Option Sftd) (cli condTrigger : Bool) : List Task :=
  (s.elim [] fun x =>
    if x.reportsSent < 1 then (if x.pscell then pscellTasks x else neighbourTasks x) else []) ++
    cliTasks cli ++
    (if condTrigger then [] else [.evaluateReporting])

theorem cond_trigger_not_evaluated (s : Option Sftd) (cli : Bool) :
    Task.evaluateReporting ∉ tasks s cli true := by
  cases s with
  | none => cases cli <;> simp [tasks, cliTasks]
  | some x =>
    cases x with
    | mk p e r i => cases p <;> cases e <;> cases r <;> cases cli <;>
        simp [tasks, cliTasks, pscellTasks, neighbourTasks]

/-! ## Examples -/

#guard tasks none true false = [.cliResources, .evaluateReporting]
-- SFTD is measured only until it has been reported once.
#guard tasks (some { pscell := true, reportsSent := 1 }) false false = [.evaluateReporting]

end FiveGLean.TS38331.MeasPerformance
