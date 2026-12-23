/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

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

structure Situation where
  securityActivated : Bool := true
  /-- SRB2 and a DRB or MRB (for IAB and NCR, SRB2) are set up. -/
  bearersSetUp : Bool := true
  t316 : Bool := false
  scg : Option Scg := none
  scgId : Option Nat := none
  /-- PSCell change or addition ongoing. -/
  pscellChange : Bool := false
  fastRecoveryReport : Bool := false
  deriving Repr, DecidableEq

inductive Action where
  | idle (cause : String)
  | mcgFailureInformation
  | reestablish
  deriving Repr, DecidableEq

structure Report where
  recoveryFailure : Option String := none
  pscell : Option Nat := none
  scgFailureCause : Option Nat := none
  elapsedScgFailure : Option Nat := none
  deriving Repr, DecidableEq

def mcgRecovery (s : Situation) : Bool :=
  s.t316 && !s.pscellChange &&
    (match s.scg with
      | some .active => true
      | _ => false)

@[req "REQ-38331-5.3.10.3-026" "REQ-38331-5.3.10.3-028" "REQ-38331-5.3.10.3-030"
  "REQ-38331-5.3.10.3-031"]
def action (s : Situation) : Action :=
  if !s.securityActivated then .idle "other"
  else if !s.bearersSetUp then .idle "RRC connection failure"
  else if mcgRecovery s then .mcgFailureInformation
  else .reestablish

@[req "REQ-38331-5.3.10.3-037" "REQ-38331-5.3.10.3-038"]
theorem fast_recovery_needs_usable_scg (s : Situation)
    (h : action s = .mcgFailureInformation) : s.scg = some .active ∧ s.t316 = true := by
  unfold action at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · next m =>
        unfold mcgRecovery at m
        simp only [Bool.and_eq_true] at m
        refine ⟨?_, m.1.1⟩
        cases k : s.scg with
        | none => simp [k] at m
        | some g => cases g <;> simp [k] at m ⊢
      · simp at h

/-- The report is stored once security is activated. -/
@[req "REQ-38331-5.3.10.3-027" "REQ-38331-5.3.10.3-029"]
def storesReport (s : Situation) : Bool := s.securityActivated

/-- Why fast MCG recovery was not possible, for the report. -/
@[req "REQ-38331-5.3.10.3-032" "REQ-38331-5.3.10.3-033" "REQ-38331-5.3.10.3-034"
  "REQ-38331-5.3.10.3-035"]
def report (s : Situation) : Report :=
  if !(s.fastRecoveryReport && s.t316) then {}
  else
    match s.scg with
    | some .deactivated => { recoveryFailure := some "scg-Deactivated", pscell := s.scgId }
    | some (.suspended cause elapsed) =>
      { pscell := s.scgId, scgFailureCause := some cause, elapsedScgFailure := some elapsed }
    | _ => {}

@[req "REQ-38331-5.3.10.3-036"]
theorem elapsed_only_after_scg_failure (s : Situation) (n : Nat)
    (h : (report s).elapsedScgFailure = some n) : ∃ c, s.scg = some (.suspended c n) := by
  unfold report at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · next c e k =>
      simp only [Option.some.injEq] at h
      exact ⟨c, h ▸ k⟩
    · simp at h

/-! ## Examples -/

#guard action { scg := some .active, t316 := true } = .mcgFailureInformation
#guard action { scg := some .deactivated, t316 := true } = .reestablish

end FiveGLean.TS38331.McgRlf
