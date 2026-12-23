/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29565.Basic
import FiveGLean.TS29571.Misc

/-!
# Authorization against the UE's Time Synchronization Subscription data

The decisions that clauses 5.2.2.5.2 and 5.4.2.2.2 take from the subscription data of the UDM:
whether the service is allowed, the Uu error budget, the periods of authorized start and stop
times, the authorized coverage area and the clock quality acceptance criteria.

"Within" is read as: a budget not above the authorized one; a time window inside one authorized
period; a list of values included in the authorized list; a numeric clock quality value not above
the authorized one (AMB-2956501).
-/

namespace FiveGLean.TS29565

open FiveGLean.Spec
open FiveGLean.TS29571 (Supi ClockQuality ClockQualityAcceptanceCriterion)

/-- `TemporalValidity` (TS 29.514): a missing bound is open. -/
structure TemporalValidity where
  start : Option Time := none
  stop : Option Time := none
  deriving DecidableEq, Repr

/-- The requested window applies at time `now`. -/
def TemporalValidity.appliesAt (v : TemporalValidity) (now : Time) : Bool :=
  v.start.all (· ≤ now) && v.stop.all (now < ·)

/-- A validity condition that may be absent applies at `now`. -/
def appliesAt (v : Option TemporalValidity) (now : Time) : Bool := v.all (·.appliesAt now)

/-- Clock quality detail level requested by the AF. -/
inductive ClockDetail where
  | acceptIndication
  | metrics
  deriving DecidableEq, Repr

/-- What the subscription data authorizes for clock quality reporting. -/
structure ClockAuth where
  levels : List ClockDetail := []
  criteria : ClockQualityAcceptanceCriterion := {}
  deriving DecidableEq, Repr

/-- The UE's Time Synchronization Subscription data. -/
structure SubData where
  /-- AF-provided (g)PTP based time synchronization is allowed. -/
  gptpAllowed : Bool := false
  /-- AF-provided access stratum time distribution is allowed. -/
  astiAllowed : Bool := false
  /-- Authorized Uu time synchronization error budget, in nanoseconds. -/
  uuBudget : Option Nat := none
  /-- Authorized time synchronization coverage area. -/
  area : Option Area := none
  /-- Periods of authorized start and stop times. -/
  periods : Option (List (Time × Time)) := none
  clock : Option ClockAuth := none
  deriving DecidableEq, Repr

/-- A requested budget is within the authorized one when the subscription bounds it. -/
def budgetOk (authorized requested : Option Nat) : Bool :=
  match authorized, requested with
  | some a, some r => r ≤ a
  | _, _ => true

/-- A requested validity window lies within one of the authorized periods. A missing start is the
current time and a missing stop is unbounded, which no bounded period contains. -/
def periodOk (periods : Option (List (Time × Time))) (requested : Option TemporalValidity)
    (now : Time) : Bool :=
  match periods, requested with
  | some ps, some v =>
    ps.any fun p => p.1 ≤ v.start.getD now && v.stop.any (· ≤ p.2)
  | _, _ => true

theorem periodOk_within {ps : List (Time × Time)} {v : TemporalValidity} {now s : Time}
    (h : periodOk (some ps) (some v) now = true) (hs : v.stop = some s) :
    ∃ p ∈ ps, p.1 ≤ v.start.getD now ∧ s ≤ p.2 := by
  simp only [periodOk, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, hs,
    Option.any_some] at h
  exact h

/-- The parameters of the requested clock quality acceptance criterion that the authorized one
does not cover. Each parameter is evaluated individually. -/
def unacceptable (authorized requested : ClockQualityAcceptanceCriterion) : List String :=
  let within (a r : Option Nat) := a.all fun a => r.all (· ≤ a)
  let flag (a r : Option Bool) := a.all fun a => r.all (· == a)
  let a := authorized.clockQuality.getD {}
  let r := requested.clockQuality.getD {}
  [("synchronizationState",
      requested.synchronizationState.all authorized.synchronizationState.contains),
   ("parentTimeSource", requested.parentTimeSource.all authorized.parentTimeSource.contains),
   ("traceabilityToGnss", flag a.traceabilityToGnss r.traceabilityToGnss),
   ("traceabilityToUtc", flag a.traceabilityToUtc r.traceabilityToUtc),
   ("frequencyStability", within (a.frequencyStability.map Int.toNat)
      (r.frequencyStability.map Int.toNat)),
   ("clockAccuracyValue", within (a.clockAccuracyValue.map Int.toNat)
      (r.clockAccuracyValue.map Int.toNat))].filterMap
    fun p => if p.2 then none else some p.1

/-- A criterion is within itself. -/
theorem unacceptable_self (c : ClockQualityAcceptanceCriterion) : unacceptable c c = [] := by
  have hs : c.synchronizationState.all c.synchronizationState.contains = true := by
    simp [List.all_eq_true]
  have ht : c.parentTimeSource.all c.parentTimeSource.contains = true := by
    simp [List.all_eq_true]
  have hn : ∀ o : Option Nat, (o.all fun a => o.all (· ≤ a)) = true := by
    intro o; cases o <;> simp
  have hb : ∀ o : Option Bool, (o.all fun a => o.all (· == a)) = true := by
    intro o; cases o <;> simp
  simp [unacceptable, hs, ht, hn, hb]

/-- What the AF requests for one UE, for either time distribution method. -/
structure Wanted where
  budget : Option Nat := none
  validity : Option TemporalValidity := none
  clockDetail : Option ClockDetail := none
  criteria : Option ClockQualityAcceptanceCriterion := none
  deriving DecidableEq, Repr

/-- The requested clock quality information is within the authorized one. -/
def clockOk (authorized : Option ClockAuth) (w : Wanted) : Bool :=
  match authorized with
  | none => true
  | some a =>
    w.clockDetail.all a.levels.contains &&
    w.criteria.all fun c => (unacceptable a.criteria c).isEmpty

/-- The parameters allowed by subscription: the Uu budget, the validity periods and the clock
quality. `allowed` is the flag of the method (`gptpAllowed` or `astiAllowed`). -/
@[req "REQ-29565-5.4.2.2.2-018" "REQ-29565-5.4.2.2.2-019"]
def authorizedUe (allowed : Bool) (d : SubData) (w : Wanted) (now : Time) : Bool :=
  allowed && budgetOk d.uuBudget w.budget && periodOk d.periods w.validity now &&
    clockOk d.clock w

theorem authorizedUe_allowed {a : Bool} {d : SubData} {w : Wanted} {now : Time}
    (h : authorizedUe a d w now = true) : a = true := by
  simp only [authorizedUe, Bool.and_eq_true] at h
  exact h.1.1.1

theorem authorizedUe_budget {a : Bool} {d : SubData} {w : Wanted} {now r m : Nat}
    (h : authorizedUe a d w now = true) (hr : w.budget = some r) (hm : d.uuBudget = some m) :
    r ≤ m := by
  simp only [authorizedUe, Bool.and_eq_true, budgetOk, hr, hm, decide_eq_true_eq] at h
  exact h.1.1.2

/-- A UE whose clock quality request has a parameter that is not acceptable is refused. -/
theorem unacceptable_refused {a : Bool} {d : SubData} {w : Wanted} {now : Time}
    {auth : ClockAuth} {c : ClockQualityAcceptanceCriterion} (hd : d.clock = some auth)
    (hw : w.criteria = some c) (hu : unacceptable auth.criteria c ≠ []) :
    authorizedUe a d w now = false := by
  simp [authorizedUe, clockOk, hd, hw, hu]

/-! ## Coverage area -/

/-- The tracking areas of both lists, in the order of the requested one. -/
def intersect (requested authorized : Area) : Area :=
  requested.filter authorized.contains

theorem mem_intersect (r a : Area) (t : Ta) : t ∈ intersect r a ↔ t ∈ r ∧ t ∈ a := by
  simp [intersect]

/-- The applicable coverage area: the requested area restricted to the authorized one, the whole
requested area when the subscription does not restrict it. `none` means that there is no overlap
and the AF request is rejected. -/
@[req "REQ-29565-5.2.2.5.2-018" "REQ-29565-5.4.2.2.2-020"]
def effectiveArea (requested : Area) (authorized : Option Area) : Option Area :=
  let a := match authorized with
    | none => requested
    | some a => intersect requested a
  if a.isEmpty then none else some a

/-- The applicable area never contains a tracking area that the AF did not request or that the
subscription does not authorize. -/
theorem effectiveArea_sound {r : Area} {a : Option Area} {e : Area}
    (h : effectiveArea r a = some e) :
    ∀ t ∈ e, t ∈ r ∧ ∀ x, a = some x → t ∈ x := by
  intro t ht
  unfold effectiveArea at h
  cases a with
  | none =>
    simp only at h
    split at h
    · simp at h
    · cases h; exact ⟨ht, by simp⟩
  | some x =>
    simp only at h
    split at h
    · simp at h
    · cases h
      have := (mem_intersect r x t).mp ht
      exact ⟨this.1, fun y hy => by cases hy; exact this.2⟩

theorem effectiveArea_none_iff {r a : Area} :
    effectiveArea r (some a) = none ↔ ∀ t ∈ r, t ∉ a := by
  simp [effectiveArea, intersect, List.filter_eq_nil_iff]

/-- The sentence of clause 5.4.2.2.2 item a, read literally: a requested area inside the
authorized one is replaced by the whole authorized area. -/
def literalAstiArea (requested authorized : Area) : Area :=
  if requested.all authorized.contains then authorized else intersect requested authorized

/-- The literal sentence enables time distribution in a tracking area that the AF never requested,
unlike clause 5.2.2.5.2, which states the inclusion the other way round (AMB-2956502). -/
theorem literalAstiArea_widens :
    ∃ r a : Area, ∃ t ∈ literalAstiArea r a, t ∉ r := by
  refine ⟨[⟨⟨"001", "01"⟩, "0001"⟩], [⟨⟨"001", "01"⟩, "0001"⟩, ⟨⟨"001", "01"⟩, "0002"⟩],
    ⟨⟨"001", "01"⟩, "0002"⟩, by decide, by decide⟩

end FiveGLean.TS29565
