/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clauses 5.6.13 and 5.6.26: SCG and MCG failure information

On a secondary cell group failure the UE stops the SCG and tells the network
over the MCG. On a master cell group failure (fast MCG recovery) it suspends
the MCG and reports over the SCG, falling back to re-establishment when T316
expires. Both procedures start only while neither cell group is suspended, so a
failure of one cell group never leads to a report sent over the other suspended
one; the theorems at the end state this for every sequence of events.

Not modelled: the measurement results in the messages.
-/

namespace FiveGLean.TS36331.LinkFailure

/-- The parts of the UE that the two procedures touch. -/
structure State where
  /-- MCG transmission is suspended for all SRBs and DRBs, except SRB0. -/
  mcgSuspended : Bool := false
  /-- All SCG DRBs are suspended, and SCG transmission for split DRBs. -/
  scgSuspended : Bool := false
  scgDeactivated : Bool := false
  t316Configured : Bool := false
  t307 : Bool := false
  t310 : Bool := false
  t312 : Bool := false
  t316 : Bool := false
  choEvaluation : Bool := false
  cpcEvaluation : Bool := false
  deriving Repr, DecidableEq

/-- What the UE does next. -/
inductive Output
  | resetScgMac
  | resetMcgMac
  /-- `SCGFailureInformation` towards the E-UTRA MCG. -/
  | scgFailureInformation
  /-- `SCGFailureInformationEUTRA` via the NR MCG (NE-DC). -/
  | scgFailureViaNrMcg
  /-- `MCGFailureInformation` over the split SRB1. -/
  | mcgFailureViaSrb1
  /-- `MCGFailureInformation` in `ULInformationTransferMRDC` over SRB3. -/
  | mcgFailureViaSrb3
  | reestablishment
  deriving Repr, DecidableEq

def Output.isReport : Output → Bool
  | .scgFailureInformation | .scgFailureViaNrMcg | .mcgFailureViaSrb1
  | .mcgFailureViaSrb3 => true
  | _ => false

/-- The steps of the SCG failure procedure (clause 5.6.13.2): suspend the SCG,
reset its MAC, stop T307 and report over the MCG. -/
@[req "REQ-36331-5.6.13.2-001" "REQ-36331-5.6.13.2-002" "REQ-36331-5.6.13.2-003"
  "REQ-36331-5.6.13.2-004"]
def scgFailure (s : State) (neDc : Bool) : State × List Output :=
  ({ s with scgSuspended := true, t307 := false },
    [.resetScgMac, if neDc then .scgFailureViaNrMcg else .scgFailureInformation])

/-- With NE-DC the report goes through the NR master cell group. -/
@[req "REQ-36331-5.6.13.2-005" "REQ-36331-5.6.13.2-006"]
theorem scg_report_path (s : State) (neDc : Bool) :
    (if neDc then Output.scgFailureViaNrMcg else .scgFailureInformation) ∈
      (scgFailure s neDc).2 := by
  simp [scgFailure]

/-- The steps of the MCG failure procedure (clauses 5.6.26.2 and 5.6.26.4):
stop the radio link timers, suspend the MCG, reset its MAC, stop conditional
reconfiguration evaluation, start T316 and report over the split SRB1 if it
exists, else over SRB3. -/
@[req "REQ-36331-5.6.26.2-002" "REQ-36331-5.6.26.2-003" "REQ-36331-5.6.26.2-004"
  "REQ-36331-5.6.26.2-006"]
def mcgFailure (s : State) (splitSrb1 : Bool) : State × List Output :=
  ({ s with
      mcgSuspended := true, t310 := false, t312 := false, t316 := true,
      choEvaluation := false, cpcEvaluation := false },
    [.resetMcgMac, if splitSrb1 then .mcgFailureViaSrb1 else .mcgFailureViaSrb3])

/-- Conditional handover and PSCell change evaluation both stop, the MCG MAC is
reset and `MCGFailureInformation` is sent. -/
@[req "REQ-36331-5.6.26.2-005" "REQ-36331-5.6.26.2-007" "REQ-36331-5.6.26.2-008"]
theorem mcgFailure_stops_evaluation (s : State) (splitSrb1 : Bool) :
    (mcgFailure s splitSrb1).1.cpcEvaluation = false ∧
      (mcgFailure s splitSrb1).1.choEvaluation = false ∧
      .resetMcgMac ∈ (mcgFailure s splitSrb1).2 ∧
      (.mcgFailureViaSrb1 ∈ (mcgFailure s splitSrb1).2 ∨
        .mcgFailureViaSrb3 ∈ (mcgFailure s splitSrb1).2) := by
  cases splitSrb1 <;> simp [mcgFailure]

/-- T316 starts, and the report takes the split SRB1 or else SRB3. -/
@[req "REQ-36331-5.6.26.4-008" "REQ-36331-5.6.26.4-009" "REQ-36331-5.6.26.4-010"]
theorem mcg_report_path (s : State) (splitSrb1 : Bool) :
    (mcgFailure s splitSrb1).1.t316 = true ∧
      (if splitSrb1 then Output.mcgFailureViaSrb1 else .mcgFailureViaSrb3) ∈
        (mcgFailure s splitSrb1).2 := by
  simp [mcgFailure]

/-- Expiry of T316 (clause 5.6.26.5): re-establish. -/
@[req "REQ-36331-5.6.26.5-002"]
def onT316Expiry (s : State) : State × List Output :=
  if s.t316 then ({ s with t316 := false }, [.reestablishment]) else (s, [])

/-! ## The procedures as a state machine -/

/-- Neither cell group is suspended. -/
def State.intact (s : State) : Bool := !s.mcgSuspended && !s.scgSuspended

/-- The conditions to initiate fast MCG recovery: split SRB1 or SRB3, no
suspended cell group, an activated SCG, T316 configured and not running. -/
def State.mayRecover (s : State) (splitSrb1 srb3 : Bool) : Bool :=
  (splitSrb1 || srb3) && s.intact && !s.scgDeactivated && s.t316Configured && !s.t316

inductive Event
  | scgFailureDetected (neDc : Bool)
  | mcgRadioLinkFailure (splitSrb1 srb3 : Bool)
  | t316Expiry
  deriving Repr, DecidableEq

/-- One event. A failure that does not meet the initiation conditions is not
handled here. -/
def step (s : State) : Event → State × List Output
  | .scgFailureDetected neDc => if s.intact then scgFailure s neDc else (s, [])
  | .mcgRadioLinkFailure splitSrb1 srb3 =>
    if s.mayRecover splitSrb1 srb3 then mcgFailure s splitSrb1 else (s, [])
  | .t316Expiry => onT316Expiry s

def run (s : State) : List Event → State × List Output
  | [] => (s, [])
  | e :: es =>
    let r := step s e
    let t := run r.1 es
    (t.1, r.2 ++ t.2)

/-- Once a cell group is suspended, no further failure is reported. -/
theorem step_silent_when_suspended (s : State) (e : Event) (h : s.intact = false) :
    (step s e).1.intact = false ∧ (step s e).2.countP Output.isReport = 0 := by
  cases e with
  | scgFailureDetected n => simp [step, h]
  | mcgRadioLinkFailure a b => simp [step, State.mayRecover, h]
  | t316Expiry =>
    by_cases ht : s.t316 = true
    · simp_all [step, onT316Expiry, State.intact, Output.isReport]
    · simp [step, onT316Expiry, ht, h]

theorem run_silent_when_suspended (es : List Event) (s : State) (h : s.intact = false) :
    (run s es).2.countP Output.isReport = 0 := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    have hs := step_silent_when_suspended s e h
    simp [run, List.countP_append, hs.2, ih _ hs.1]

/-- A step reports at most once, and a step that reports leaves a cell group
suspended. -/
theorem step_reports_once (s : State) (e : Event) :
    (step s e).2.countP Output.isReport = 0 ∨
      ((step s e).2.countP Output.isReport = 1 ∧ (step s e).1.intact = false) := by
  cases e with
  | scgFailureDetected n =>
    by_cases h : s.intact = true
    · cases n <;> simp_all [step, scgFailure, State.intact, Output.isReport]
    · simp [step, h]
  | mcgRadioLinkFailure a b =>
    by_cases h : s.mayRecover a b = true
    · cases a <;> simp [step, h, mcgFailure, State.intact, Output.isReport]
    · simp [step, h]
  | t316Expiry =>
    left
    by_cases ht : s.t316 = true
    · simp [step, onT316Expiry, ht, Output.isReport]
    · simp [step, onT316Expiry, ht]

/-- Whatever happens, the UE sends at most one SCG or MCG failure report until
the network reconfigures it. -/
theorem run_reports_at_most_once (es : List Event) (s : State) :
    (run s es).2.countP Output.isReport ≤ 1 := by
  induction es generalizing s with
  | nil => simp [run]
  | cons e es ih =>
    simp only [run, List.countP_append]
    rcases step_reports_once s e with h | ⟨h, hi⟩
    · rw [h]; simpa using ih _
    · rw [h, run_silent_when_suspended es _ hi]
      exact Nat.le_refl _

/-- T316 runs only while the MCG is suspended. -/
theorem t316_means_mcg_suspended (s : State) (e : Event)
    (h : s.t316 = true → s.mcgSuspended = true) :
    (step s e).1.t316 = true → (step s e).1.mcgSuspended = true := by
  cases e with
  | scgFailureDetected n =>
    by_cases hi : s.intact = true
    · simpa [step, hi, scgFailure] using h
    · simpa [step, hi] using h
  | mcgRadioLinkFailure a b =>
    by_cases hm : s.mayRecover a b = true
    · simp [step, hm, mcgFailure]
    · simpa [step, hm] using h
  | t316Expiry =>
    by_cases ht : s.t316 = true
    · simp [step, onT316Expiry, ht]
    · simp [step, onT316Expiry, ht]

/-- After an MCG failure the expiry of T316 leads to re-establishment. -/
theorem failure_then_expiry (s : State) (b : Bool) :
    (onT316Expiry (mcgFailure s b).1).2 = [.reestablishment] := by
  simp [onT316Expiry, mcgFailure]

/-- An SCG failure leaves the MCG untouched. -/
theorem scg_keeps_mcg (s : State) (n : Bool) :
    (scgFailure s n).1.mcgSuspended = s.mcgSuspended := rfl

end FiveGLean.TS36331.LinkFailure
