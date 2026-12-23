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
  /-- The value the prohibit timer was started with, while it runs. -/
  timer : Option Nat := none
  deriving Repr, DecidableEq

/-- Whether the first report after configuration is sent for this preference.
Overheating is reported once detected, and the NR SCG deactivation preference
once the UE prefers the SCG deactivated (`0` stands for neither). -/
def reportsFirst (k : Kind) (pref : Nat) : Bool :=
  match k with
  | .overheating | .scgDeactivation => pref != 0
  | _ => true

/-- Whether a report is due for the current preference. -/
def due (k : Kind) (s : State) (pref : Nat) : Bool :=
  match s.last with
  | none => reportsFirst k pref
  | some v => v != pref && s.timer.isNone

/-- Whether sending a report of this kind starts the timer. For the power
preference it starts only when the UE does not prefer power saving (`0`). -/
def startsTimer (k : Kind) (pref : Nat) : Bool :=
  match k with
  | .sps => false
  | .power => pref != 0
  | _ => true

/-- One evaluation of the procedure for a configured kind, with the value of
its prohibit timer: the new state and whether `UEAssistanceInformation` is
sent. -/
def evaluate (k : Kind) (s : State) (pref prohibit : Nat) : State × Bool :=
  if due k s pref then
    (⟨some pref, if startsTimer k pref then some prohibit else none⟩, true)
  else (s, false)

/-- A power preference is sent the first time, then when it changed and T340 is
not running. T340 starts with `powerPrefIndicationTimer` only when the UE does
not prefer power saving (`0`). -/
@[req "REQ-36331-5.6.10.2-009" "REQ-36331-5.6.10.2-010"]
theorem power_report (s : State) (p t : Nat) :
    ((evaluate .power s p t).2 = true ↔
        s.last = none ∨ (∃ v, s.last = some v ∧ v ≠ p ∧ s.timer = none)) ∧
      ((evaluate .power s p t).2 = true →
        (evaluate .power s p t).1 = ⟨some p, if p = 0 then none else some t⟩) := by
  rcases s with ⟨_ | v, _ | w⟩ <;> simp [evaluate, due, reportsFirst, startsTimer] <;> split <;> simp_all

/-- SPS assistance information is sent the first time and whenever it changed;
it has no prohibit timer. -/
@[req "REQ-36331-5.6.10.2-013"]
theorem sps_report (s : State) (p t : Nat) :
    ((evaluate .sps s p t).2 = true ↔
        s.last = none ∨ (∃ v, s.last = some v ∧ v ≠ p ∧ s.timer = none)) ∧
      ((evaluate .sps s p t).2 = true → (evaluate .sps s p t).1 = ⟨some p, none⟩) := by
  rcases s with ⟨_ | v, _ | w⟩ <;> simp [evaluate, due, reportsFirst, startsTimer] <;> split <;> simp_all

/-- A bandwidth preference is sent the first time, then when it changed and
T341 is not running; sending it starts T341 with
`bw-PreferenceIndicationTimer`. -/
@[req "REQ-36331-5.6.10.2-011" "REQ-36331-5.6.10.2-012"]
theorem bandwidth_report (s : State) (p t : Nat) :
    ((evaluate .bandwidth s p t).2 = true ↔
        s.last = none ∨ (∃ v, s.last = some v ∧ v ≠ p ∧ s.timer = none)) ∧
      ((evaluate .bandwidth s p t).2 = true →
        (evaluate .bandwidth s p t).1 = ⟨some p, some t⟩) := by
  rcases s with ⟨_ | v, _ | w⟩ <;> simp [evaluate, due, reportsFirst, startsTimer] <;> split <;> simp_all

/-- A delay budget report is sent the first time, then when it changed and T342
is not running; sending it starts T342 with
`delayBudgetReportingProhibitTimer`. -/
@[req "REQ-36331-5.6.10.2-016" "REQ-36331-5.6.10.2-017"]
theorem delayBudget_report (s : State) (p t : Nat) :
    ((evaluate .delayBudget s p t).2 = true ↔
        s.last = none ∨ (∃ v, s.last = some v ∧ v ≠ p ∧ s.timer = none)) ∧
      ((evaluate .delayBudget s p t).2 = true →
        (evaluate .delayBudget s p t).1 = ⟨some p, some t⟩) := by
  rcases s with ⟨_ | v, _ | w⟩ <;> simp [evaluate, due, reportsFirst, startsTimer] <;> split <;> simp_all

/-- Overheating assistance is sent once detected (`0` is no overheating), then
when it changed and T345 is not running; sending it starts T345 with
`overheatingIndicationProhibitTimer`. -/
@[req "REQ-36331-5.6.10.2-018" "REQ-36331-5.6.10.2-019"]
theorem overheating_report (s : State) (p t : Nat) :
    ((evaluate .overheating s p t).2 = true ↔
        s.last = none ∧ p ≠ 0 ∨ (∃ v, s.last = some v ∧ v ≠ p ∧ s.timer = none)) ∧
      ((evaluate .overheating s p t).2 = true →
        (evaluate .overheating s p t).1 = ⟨some p, some t⟩) := by
  rcases s with ⟨_ | v, _ | w⟩ <;> simp [evaluate, due, reportsFirst, startsTimer] <;> split <;> simp_all

/-- The NR SCG deactivation preference is sent once the UE prefers the SCG
deactivated (`0` is no preference), then when it changed and T346 is not
running; sending it starts T346 with
`scg-DeactivationPreferenceProhibitTimer`. -/
@[req "REQ-36331-5.6.10.2-020" "REQ-36331-5.6.10.2-021"]
theorem scgDeactivation_report (s : State) (p t : Nat) :
    ((evaluate .scgDeactivation s p t).2 = true ↔
        s.last = none ∧ p ≠ 0 ∨ (∃ v, s.last = some v ∧ v ≠ p ∧ s.timer = none)) ∧
      ((evaluate .scgDeactivation s p t).2 = true →
        (evaluate .scgDeactivation s p t).1 = ⟨some p, some t⟩) := by
  rcases s with ⟨_ | v, _ | w⟩ <;> simp [evaluate, due, reportsFirst, startsTimer] <;> split <;> simp_all

/-- Expiry of the prohibit timer. -/
def expire (s : State) : State := { s with timer := none }

/-- While the prohibit timer runs, a reported kind is not reported again. -/
theorem prohibited (k : Kind) (s : State) (p t v w : Nat) (h : s.last = some v)
    (ht : s.timer = some w) : (evaluate k s p t).2 = false := by
  simp [evaluate, due, h, ht]

/-- An unchanged preference is never reported again. -/
theorem unchanged (k : Kind) (s : State) (p t : Nat) (h : s.last = some p) :
    (evaluate k s p t).2 = false := by
  simp [evaluate, due, h]

/-- The first evaluation after configuration reports, unless there is neither
overheating nor a wish to deactivate the SCG to tell. -/
theorem first_reports (k : Kind) (p t : Nat) :
    (evaluate k {} p t).2 = reportsFirst k p := by
  cases h : reportsFirst k p <;> simp [evaluate, due, h]

/-- After a report the same preference is not sent twice. -/
theorem no_repeat (k : Kind) (s : State) (p t : Nat) :
    (evaluate k (evaluate k s p t).1 p t).2 = false := by
  cases h : due k s p
  · have h1 : evaluate k s p t = (s, false) := by simp [evaluate, h]
    simp [h1]
  · have h1 : (evaluate k s p t).1.last = some p := by simp [evaluate, h]
    exact unchanged k _ p t h1

/-! ## Between two expiries of the prohibit timer -/

/-- The reports sent while the preference takes the values `prefs` and the
prohibit timer, configured with `t`, does not expire. -/
def reports (k : Kind) (t : Nat) (s : State) : List Nat → Nat
  | [] => 0
  | p :: ps =>
    let r := evaluate k s p t
    (if r.2 then 1 else 0) + reports k t r.1 ps

/-- With a running timer nothing more is sent, whatever the preference does. -/
theorem reports_prohibited (k : Kind) (t : Nat) (s : State) (v w : Nat)
    (h : s.last = some v) (ht : s.timer = some w) (l : List Nat) :
    reports k t s l = 0 := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    have he : evaluate k s p t = (s, false) := by simp [evaluate, due, h, ht]
    simp [reports, he, ih]

/-- For the reports that always start their timer, at most one is sent between
two expiries, however often the preference changes. -/
theorem at_most_one_report (k : Kind) (hs : k ≠ .sps) (hp : k ≠ .power) (t : Nat)
    (s : State) (l : List Nat) : reports k t s l ≤ 1 := by
  have ht : ∀ p, startsTimer k p = true := by
    intro p
    cases k <;> simp_all [startsTimer]
  induction l generalizing s with
  | nil => simp [reports]
  | cons p ps ih =>
    cases hd : due k s p
    · have he : evaluate k s p t = (s, false) := by simp [evaluate, hd]
      simpa [reports, he] using ih s
    · have he : evaluate k s p t = (⟨some p, some t⟩, true) := by simp [evaluate, hd, ht]
      have h0 := reports_prohibited k t ⟨some p, some t⟩ p t rfl rfl ps
      simp [reports, he, h0]

end FiveGLean.TS36331.UeAssistance
