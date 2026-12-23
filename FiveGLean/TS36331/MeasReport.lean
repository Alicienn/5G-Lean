/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clauses 5.5.4 and 5.5.5: measurement report triggering

The life of the `VarMeasReportList` entry of one measurement identity: cells
enter and leave the event (after time to trigger, decided by
`FiveGLean.TS36331.MeasEvents` and the environment), reports are sent and
repeated by the periodical reporting timer until `reportAmount` is reached.

Not modelled: `numberOfTriggeringCells`, CSI-RS resources, sidelink pools,
CGI. The cell results of `measResults` are in `MeasContents.lean`.
-/

namespace FiveGLean.TS36331.MeasReport

/-- The fields of a reporting configuration that drive reporting. -/
structure ReportCfg where
  /-- `triggerType` is `periodical` (otherwise `event`). -/
  periodical : Bool := false
  reportOnLeave : Bool := false
  /-- `reportAmount`; `none` is `infinity`. -/
  amount : Option Nat := none
  maxReportCells : Nat := 8
  deriving Repr, DecidableEq

/-- A `VarMeasReportList` entry, with the state of the periodical reporting
timer. -/
structure Entry where
  cells : List Nat := []
  sent : Nat := 0
  timer : Bool := false
  deriving Repr, DecidableEq

/-- The reporting state of one measurement identity. -/
structure State where
  entry : Option Entry := none
  /-- The identity has been removed from `measIdList`. -/
  removed : Bool := false
  deriving Repr, DecidableEq

/-- Whether another report is due after `sent` reports. -/
def more (c : ReportCfg) (sent : Nat) : Bool :=
  match c.amount with
  | some n => decide (sent < n)
  | none => true

/-- The measurement reporting procedure (clause 5.5.5.1): report at most
`maxReportCells` cells, count the report, and restart the periodical timer
while fewer than `reportAmount` reports were sent. A periodical identity that
is done is removed. -/
@[req "REQ-36331-5.5.5.1-002" "REQ-36331-5.5.5.1-003"]
def send (c : ReportCfg) (e : Entry) : State × List (List Nat) :=
  let report := e.cells.take c.maxReportCells
  let sent := e.sent + 1
  if more c sent then ({ entry := some { e with sent, timer := true } }, [report])
  else if c.periodical then ({ entry := none, removed := true }, [report])
  else ({ entry := some { e with sent, timer := false } }, [report])

/-- Inputs for one measurement identity. -/
inductive Input where
  /-- Cells that fulfilled the entering condition during time to trigger. -/
  | enter (cells : List Nat)
  /-- Cells that fulfilled the leaving condition during time to trigger. -/
  | leave (cells : List Nat)
  | periodicExpiry
  deriving Repr, DecidableEq

/-- Reporting triggering (clause 5.5.4.1), after successful security
activation. -/
@[req "REQ-36331-5.5.4.1-001" "REQ-36331-5.5.5.1-001"]
def step (c : ReportCfg) (secured : Bool) (s : State) : Input → State × List (List Nat)
  | .enter cells =>
    if !secured || s.removed then (s, [])
    else
      let old := s.entry.getD {}
      match cells.filter fun x => !old.cells.contains x with
      | [] => (s, [])
      | new => send c { old with cells := old.cells ++ new, sent := 0 }
  | .leave cells =>
    match s.entry with
    | some e =>
      if !secured || s.removed || !(cells.any e.cells.contains) then (s, [])
      else
        let e' := { e with cells := e.cells.filter fun x => !cells.contains x }
        let r := if c.reportOnLeave then send c e' else ({ s with entry := some e' }, [])
        if e'.cells.isEmpty then ({ r.1 with entry := none }, r.2) else r
    | none => (s, [])
  | .periodicExpiry =>
    match s.entry with
    | some e => if secured && !s.removed && e.timer then send c e else (s, [])
    | none => (s, [])

/-- The periodical timer runs only while fewer than `reportAmount` reports
were sent. -/
def Inv (c : ReportCfg) (s : State) : Prop :=
  ∀ e, s.entry = some e → e.timer = true → more c e.sent = true

theorem inv_default (c : ReportCfg) : Inv c {} := fun _ h => by cases h

theorem inv_send (c : ReportCfg) (e : Entry) : Inv c (send c e).1 := by
  unfold send
  simp only
  split
  · next h =>
    intro x hx _
    cases hx
    exact h
  · split
    · intro x hx
      cases hx
    · intro x hx ht
      cases hx
      cases ht

theorem inv_step (c : ReportCfg) (b : Bool) (s : State) (i : Input) (h : Inv c s) :
    Inv c (step c b s i).1 := by
  cases i with
  | enter cells =>
    simp only [step]
    split
    · exact h
    · split
      · exact h
      · exact inv_send c _
  | leave cells =>
    simp only [step]
    split
    · next e he =>
      split
      · exact h
      · split
        · intro x hx
          cases hx
        · split
          · exact inv_send c _
          · intro x hx ht
            cases hx
            exact h e he ht
    · exact h
  | periodicExpiry =>
    simp only [step]
    split
    · split
      · exact inv_send c _
      · exact h
    · exact h

/-- Without AS security nothing is ever reported. -/
theorem no_report_unsecured (c : ReportCfg) (s : State) (i : Input) :
    (step c false s i).2 = [] := by
  cases i <;> cases h : s.entry <;> simp [step, h]

/-- Run a list of inputs, collecting the reports. -/
def run (c : ReportCfg) (is : List Input) : State × List (List Nat) :=
  is.foldl (fun a i => let r := step c true a.1 i; (r.1, a.2 ++ r.2)) ({}, [])

-- `reportAmount` r2: one report on entry, one at the first expiry, no more.
example : (run { amount := some 2 } [.enter [7], .periodicExpiry, .periodicExpiry]).2 =
    [[7], [7]] := by decide
-- A second cell entering restarts the count.
example : (run { amount := some 1 } [.enter [7], .enter [9]]).2 = [[7], [7, 9]] := by decide
-- `reportOnLeave`: the last cell leaving is reported and clears the entry.
example : (run { reportOnLeave := true, amount := some 1 } [.enter [7], .leave [7]]).2 =
    [[7], []] ∧ (run { amount := some 1 } [.enter [7], .leave [7]]).1.entry = none := by decide
-- A periodical identity is removed once its reports are sent.
example : (run { periodical := true, amount := some 1 } [.enter [1]]).1.removed = true := by
  decide

end FiveGLean.TS36331.MeasReport
