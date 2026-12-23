/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.5.3.1: SFTD, CLI and the evaluation that follows
-/

namespace FiveGLean.TS38331.MeasPerformance

open FiveGLean.Spec

inductive Task where
  | sftd (withCell : String) (idlePeriods : Bool)
  | rsrp (ofCell : String) (ssbBased : Bool)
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
  deriving Repr, DecidableEq

@[req "REQ-38331-5.5.3.1-054" "REQ-38331-5.5.3.1-055" "REQ-38331-5.5.3.1-056"
  "REQ-38331-5.5.3.1-057"]
def pscellTasks (s : Sftd) : List Task :=
  if s.eutra then
    .sftd "E-UTRA PSCell" false :: (if s.rsrp then [.rsrp "E-UTRA PSCell" false] else [])
  else .sftd "NR PSCell" false :: (if s.rsrp then [.rsrp "NR PSCell" true] else [])

@[req "REQ-38331-5.5.3.1-058" "REQ-38331-5.5.3.1-059" "REQ-38331-5.5.3.1-060"]
def neighbourTasks (s : Sftd) : List Task :=
  .sftd "NR neighbour" s.idlePeriods :: (if s.rsrp then [.rsrp "NR neighbour" true] else [])

@[req "REQ-38331-5.5.3.1-061"]
def cliTasks (cli : Bool) : List Task := if cli then [.cliResources] else []

/-- Reporting criteria are evaluated except for conditional triggers. -/
@[req "REQ-38331-5.5.3.1-062"]
def tasks (s : Option Sftd) (cli condTrigger : Bool) : List Task :=
  (s.elim [] fun x => if x.pscell then pscellTasks x else neighbourTasks x) ++ cliTasks cli ++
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

end FiveGLean.TS38331.MeasPerformance
