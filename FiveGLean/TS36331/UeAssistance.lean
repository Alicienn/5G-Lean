/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.6.10: UE assistance information

Every preference follows one rule: after being configured the UE reports it
once, then again only when it changed and the prohibit timer of that kind of
report is not running. A preference is an abstract number.

Not modelled: the contents of each preference, the RLM events (T343, T344),
the uplink data indication for a deactivated NR SCG and the embedding in NR
messages.
-/

namespace FiveGLean.TS36331.UeAssistance

/-- The kinds of report and their prohibit timers. -/
inductive Kind
  /-- Power preference, T340. -/
  | power
  /-- PDSCH and PUSCH bandwidth preference, T341. -/
  | bandwidth
  /-- SPS assistance information, without a timer. -/
  | sps
  /-- Delay budget report, T342. -/
  | delayBudget
  /-- Overheating assistance, T345. -/
  | overheating
  /-- NR SCG deactivation preference, T346. -/
  | scgDeactivation
  deriving Repr, DecidableEq

/-- The reporting state of one kind, since it was configured. -/
structure State where
  last : Option Nat := none
  timer : Bool := false
  deriving Repr, DecidableEq

/-- Whether a report is due for the current preference. -/
def due (s : State) (pref : Nat) : Bool :=
  match s.last with
  | none => true
  | some v => v != pref && !s.timer

/-- Whether sending a report of this kind starts the timer. For the power
preference it starts only when the UE does not prefer power saving (`0`). -/
def startsTimer (k : Kind) (pref : Nat) : Bool :=
  match k with
  | .sps => false
  | .power => pref != 0
  | _ => true

/-- One evaluation of the procedure for a configured kind: the new state and
whether `UEAssistanceInformation` is sent. -/
@[req "REQ-36331-5.6.10.2-009" "REQ-36331-5.6.10.2-010"]
def evaluate (k : Kind) (s : State) (pref : Nat) : State × Bool :=
  if due s pref then (⟨some pref, startsTimer k pref⟩, true) else (s, false)

/-- The bandwidth and SPS reports of the same clause. -/
@[req "REQ-36331-5.6.10.2-011" "REQ-36331-5.6.10.2-012" "REQ-36331-5.6.10.2-013"]
def evaluateBandwidthSps (bw sps : State) (bwPref spsPref : Nat) :=
  (evaluate .bandwidth bw bwPref, evaluate .sps sps spsPref)

/-- The delay budget, overheating and SCG deactivation reports. -/
@[req "REQ-36331-5.6.10.2-016" "REQ-36331-5.6.10.2-018" "REQ-36331-5.6.10.2-020"
  "REQ-36331-5.6.10.2-021"]
def evaluateOthers (k : Kind) (s : State) (pref : Nat) := evaluate k s pref

/-- Expiry of the prohibit timer. -/
def expire (s : State) : State := { s with timer := false }

/-- While the prohibit timer runs, a reported kind is not reported again. -/
theorem prohibited (k : Kind) (s : State) (p v : Nat) (h : s.last = some v)
    (ht : s.timer = true) : (evaluate k s p).2 = false := by
  simp [evaluate, due, h, ht]

/-- An unchanged preference is never reported again. -/
theorem unchanged (k : Kind) (s : State) (p : Nat) (h : s.last = some p) :
    (evaluate k s p).2 = false := by
  simp [evaluate, due, h]

/-- The first evaluation after configuration always reports. -/
theorem first_reports (k : Kind) (p : Nat) : (evaluate k {} p).2 = true := by
  simp [evaluate, due]

/-- After a report the same preference is not sent twice. -/
theorem no_repeat (k : Kind) (s : State) (p : Nat) :
    (evaluate k (evaluate k s p).1 p).2 = false := by
  cases h : due s p
  · have h1 : evaluate k s p = (s, false) := by simp [evaluate, h]
    simp [h1]
  · have h1 : (evaluate k s p).1.last = some p := by simp [evaluate, h]
    exact unchanged k _ p h1

end FiveGLean.TS36331.UeAssistance
