/-
Copyright (c) 2026 FiveGLean contributors. All rights reserved.
-/
import FiveGLean.TS38133.Handover

/-!
# NR handover test cases of annex A, derived from the requirements of clause 6.1.1

A test is a sequence of time periods saying which cells the UE can detect, together with the period
in which the handover command ends. The target cell is known when the UE could detect it in an
earlier period. The delay limit that the test states is then computed from the requirement of
clause 6.1.1 with the SMTC period of 20 ms and the SSB to PRACH occasion association period of
10 ms that the listed test cases share (see AMB-3813309 in `ambiguities.md`).
-/

namespace FiveGLean.TS38133.AnnexA

open FiveGLean.TS38133.Handover

/-- The two cells of a handover test. -/
inductive Cell where
  | source
  | target
  deriving DecidableEq, Repr

/-- A time period of a test: the cells the UE can detect during it. -/
structure Period where
  visible : List Cell
  deriving Repr

/-- A handover test case. -/
structure HandoverTest where
  periods : List Period
  /-- index of the period from whose beginning the delay is measured -/
  commandPeriod : Nat
  combo : FrCombo
  interFrequency : Bool
  ssb12Prb : Bool := false
  trsMs : Nat := 20
  assocMs : Nat := 10
  rrcMs : Nat := 10

/-- The target is known when an earlier period let the UE detect it. -/
def HandoverTest.targetKnown (t : HandoverTest) : Bool :=
  (t.periods.take t.commandPeriod).any fun p => p.visible.contains .target

/-- State of the target cell as clause 6.1.1 names it. -/
def HandoverTest.targetState (t : HandoverTest) : Target :=
  match t.targetKnown, t.interFrequency with
  | true, false => .intraKnown
  | false, false => .intraUnknown
  | true, true => .interKnownSameSsb
  | false, true => .interUnknown

/-- Inputs of the clause 6.1.1 interruption time. -/
def HandoverTest.requirement (t : HandoverTest) : NrHo :=
  { combo := t.combo, target := t.targetState, trsMs := t.trsMs, ssb12Prb := t.ssb12Prb,
    assocMs := t.assocMs }

/-- `D_handover` of the test: RRC procedure delay plus interruption. -/
def HandoverTest.limitMs (t : HandoverTest) : Nat :=
  dHandover t.rrcMs (nrInterrupt t.requirement)

/-- The test passes when the PRACH starts less than the limit after the reference time. -/
def HandoverTest.passes (t : HandoverTest) (prachStartMs : Nat) : Bool :=
  decide (prachStartMs < t.limitMs)

/-- A UE that starts the PRACH before `D_handover` elapses meets clause 6.1.1 and passes. -/
theorem HandoverTest.passes_meets_requirement (t : HandoverTest) (s : Nat)
    (h : t.passes s = true) : nrDelayOk t.rrcMs t.requirement s = true := by
  have h' : s < dHandover t.rrcMs (nrInterrupt t.requirement) := of_decide_eq_true h
  exact decide_eq_true (Nat.le_of_lt h')

/-- Boundary difference: at exactly `D_handover` clause 6.1.1 accepts the UE but the test, which
asks for strictly less, does not. -/
theorem HandoverTest.boundary (t : HandoverTest) :
    nrDelayOk t.rrcMs t.requirement t.limitMs = true ∧ t.passes t.limitMs = false := by
  simp [nrDelayOk, readyInTime, HandoverTest.limitMs, HandoverTest.passes]

private def alone : Period := ⟨[.source]⟩
private def both : Period := ⟨[.source, .target]⟩

/-- A.6.3.1.1: the UE reports the target in T2 and receives the command afterwards. -/
def fr1IntraKnown : HandoverTest :=
  { periods := [alone, both, both], commandPeriod := 2, combo := .fr1ToFr1,
    interFrequency := false }

/-- A.6.3.1.2: the target becomes detectable when the command ends. -/
def fr1IntraUnknown : HandoverTest :=
  { periods := [alone, both], commandPeriod := 1, combo := .fr1ToFr1, interFrequency := false }

/-- A.6.3.1.3 -/
def fr1InterUnknown : HandoverTest := { fr1IntraUnknown with interFrequency := true }

/-- A.6.3.1.18: unknown target with a 12 PRB SSB. -/
def fr1Ssb12 : HandoverTest := { fr1IntraUnknown with ssb12Prb := true }

/-- A.7.3.1.1 -/
def fr1ToFr2 : HandoverTest := { fr1InterUnknown with combo := .fr1ToFr2 }

/-- A.7.3.1.2 -/
def fr2Intra : HandoverTest := { fr1IntraUnknown with combo := .fr2ToFr2 }

/-- A.7.3.1.3 -/
def fr2Inter : HandoverTest := { fr1InterUnknown with combo := .fr2ToFr2 }

/-- In A.6.3.1.1 the command comes after the UE has reported the target, so it is known. -/
@[req "REQ-38133-A.6.3.1.1.2-003"]
theorem fr1IntraKnown_known : fr1IntraKnown.targetState = .intraKnown := by decide

@[req "REQ-38133-A.6.3.1.1.3-001"]
theorem fr1IntraKnown_limit : fr1IntraKnown.limitMs = 72 := by decide

@[req "REQ-38133-A.6.3.1.2.3-001"]
theorem fr1IntraUnknown_limit : fr1IntraUnknown.limitMs = 92 := by decide

@[req "REQ-38133-A.6.3.1.3.3-001"]
theorem fr1InterUnknown_limit : fr1InterUnknown.limitMs = 132 := by decide

@[req "REQ-38133-A.6.3.1.18.3-001"]
theorem fr1Ssb12_limit : fr1Ssb12.limitMs = 132 := by decide

@[req "REQ-38133-A.7.3.1.1.3-001"]
theorem fr1ToFr2_limit : fr1ToFr2.limitMs = 572 := by decide

@[req "REQ-38133-A.7.3.1.2.3-001"]
theorem fr2Intra_limit : fr2Intra.limitMs = 232 := by decide

@[req "REQ-38133-A.7.3.1.3.3-001"]
theorem fr2Inter_limit : fr2Inter.limitMs = 552 := by decide

/-- A.7.3.1.9 and A.7.3.1.10 state 772 ms for FR2-2, with beam sweeping factor 12 in clause
6.1.1.4. The same shared parameters do not reproduce it for either frequency relation (see
AMB-3813310), so those sentences are not linked here. -/
theorem fr2_2_not_reproduced :
    dHandover 10 (nrInterrupt { fr2Intra.requirement with n := 12 }) = 312 ∧
      dHandover 10 (nrInterrupt { fr2Inter.requirement with n := 12 }) = 792 := by decide

end FiveGLean.TS38133.AnnexA
