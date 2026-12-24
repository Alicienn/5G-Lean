/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.LinkFailure

/-!
# TS 38.331 clause 5.3.10.3: actions on radio link failure of the MCG

Which recovery the UE takes once the failure is declared, and what the radio
link failure report records about the SCG.
-/

namespace FiveGLean.TS38331.McgRlf

open FiveGLean.Spec

inductive Scg where
  | active
  | deactivated
  /-- Transmission suspended after an SCG failure. -/
  | suspended (cause : Nat) (elapsed : Nat)
  deriving Repr, DecidableEq

structure IndirectPath where
  suspended : Bool := false
  /-- Indirect path change or addition ongoing. -/
  changing : Bool := false
  deriving Repr, DecidableEq

structure Situation where
  securityActivated : Bool := true
  /-- SRB2 and a DRB or MRB (for IAB and NCR, SRB2) are set up. -/
  bearersSetUp : Bool := true
  t316 : Bool := false
  scg : Option Scg := none
  scgId : Option RlfReport.CellId := none
  /-- PSCell change or addition ongoing. -/
  pscellChange : Bool := false
  fastRecoveryReport : Bool := false
  /-- Multi-path, when configured. -/
  mp : Option IndirectPath := none
  deriving Repr, DecidableEq

inductive Action where
  | idle (cause : String)
  | mcgFailureInformation
  | reestablish
  deriving Repr, DecidableEq

structure Report where
  recoveryFailure : Option String := none
  pscell : Option RlfReport.Identity := none
  scgFailureCause : Option Nat := none
  elapsedScgFailure : Option Nat := none
  deriving Repr, DecidableEq

def mcgRecovery (s : Situation) : Bool :=
  s.t316 && !s.pscellChange &&
    (match s.scg with
      | some .active => true
      | _ => false)

/-- With multi-path the indirect path carries the recovery. -/
def mpRecovery (s : Situation) (p : IndirectPath) : Bool :=
  s.t316 && !p.suspended && !p.changing

@[req "REQ-38331-5.3.10.3-026" "REQ-38331-5.3.10.3-028"]
def action (s : Situation) : Action :=
  if !s.securityActivated then .idle "other"
  else if !s.bearersSetUp then .idle "RRC connection failure"
  else if s.mp.elim (mcgRecovery s) (mpRecovery s) then .mcgFailureInformation
  else .reestablish

@[req "REQ-38331-5.3.10.3-030" "REQ-38331-5.3.10.3-031"]
theorem multipath_recovery (s : Situation) (p : IndirectPath) (a : s.securityActivated = true)
    (b : s.bearersSetUp = true) (k : s.mp = some p) :
    action s = if mpRecovery s p then .mcgFailureInformation else .reestablish := by
  simp [action, a, b, k]

/-- Without multi-path the SCG carries the recovery, else the UE
re-establishes. -/
@[req "REQ-38331-5.3.10.3-037" "REQ-38331-5.3.10.3-038"]
theorem scg_recovery (s : Situation) (a : s.securityActivated = true) (b : s.bearersSetUp = true)
    (k : s.mp = none) :
    action s = if mcgRecovery s then .mcgFailureInformation else .reestablish := by
  simp [action, a, b, k]

theorem fast_recovery_needs_usable_scg (s : Situation) (a : s.securityActivated = true)
    (b : s.bearersSetUp = true) (k : s.mp = none) (h : action s = .mcgFailureInformation) :
    s.scg = some .active ∧ s.t316 = true := by
  rw [scg_recovery s a b k] at h
  split at h
  · next m =>
    unfold mcgRecovery at m
    simp only [Bool.and_eq_true] at m
    refine ⟨?_, m.1.1⟩
    cases g : s.scg with
    | none => simp [g] at m
    | some x => cases x <;> simp [g] at m ⊢
  · simp at h

/-- Why fast MCG recovery was not possible, for the report. -/
@[req "REQ-38331-5.3.10.3-032" "REQ-38331-5.3.10.3-033" "REQ-38331-5.3.10.3-034"
  "REQ-38331-5.3.10.3-035"]
def report (s : Situation) : Report :=
  if s.mp.isSome || !(s.fastRecoveryReport && s.t316) then {}
  else
    match s.scg with
    | some .deactivated => { recoveryFailure := some "scg-Deactivated", pscell := s.scgId.map RlfReport.identify }
    | some (.suspended cause elapsed) =>
      { pscell := s.scgId.map RlfReport.identify, scgFailureCause := some cause,
        elapsedScgFailure := some elapsed }
    | _ => {}

@[req "REQ-38331-5.3.10.3-036"]
theorem elapsed_only_after_scg_failure (s : Situation) (n : Nat) :
    (report s).elapsedScgFailure = some n ↔
      s.mp = none ∧ s.fastRecoveryReport = true ∧ s.t316 = true ∧
        ∃ c, s.scg = some (.suspended c n) := by
  unfold report
  cases h : s.mp <;> cases k : s.fastRecoveryReport <;> cases t : s.t316 <;>
    simp
  all_goals (split <;> simp_all)


/-! ## Examples -/

#guard action { scg := some .active, t316 := true } = .mcgFailureInformation
#guard action { scg := some .deactivated, t316 := true } = .reestablish
#guard action { t316 := true, mp := some {} } = .mcgFailureInformation

end FiveGLean.TS38331.McgRlf
