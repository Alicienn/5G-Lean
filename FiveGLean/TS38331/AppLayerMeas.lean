/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.3.5.13d: application layer measurement configuration

The QoE measurement configurations of the UE: addition and release, the RAN
visible part, pausing and resuming the report containers with their discard
policy, and the idle and inactive configuration with its PLMN list. The
requirement numbers are those of clause 5.3.5.13.8 because the converted
specification attaches this clause to it.
-/

namespace FiveGLean.TS38331.AppLayerMeas

open FiveGLean.Spec

/-- A report container waiting to be submitted: its arrival order and the
priority of its configuration (`none` without `appLayerMeasPriority`). -/
structure Report where
  order : Nat
  priority : Option Nat := none
  deriving Repr, DecidableEq

/-- One application layer measurement configuration. -/
structure Config where
  id : Nat
  paused : Bool := false
  ranVisible : Bool := false
  idleInactive : Bool := false
  stored : List Report := []
  deriving Repr, DecidableEq

/-- Instructions to upper and lower layers. -/
inductive Action where
  | forwardRelease (id : Nat)
  | discardReports (id : Nat)
  | releaseVariables (id : Nat)
  | notConfigured (id : Nat)
  | forwardContainer (id serviceType : Nat)
  | configured (id : Nat)
  | forwardSessionStartStop (id : Nat)
  | forwardRanVisible (id serviceType : Nat)
      (periodicity bufferLevelEntries playoutDelayReport : Option Nat)
  | forwardRanVisibleRelease (id : Nat)
  | discardRanVisible (id : Nat)
  | submitRemainingSegments (id : Nat)
  | suspendSubmission (id : Nat)
  | submit (id : Nat) (order : Nat)
  | resumeSubmission (id : Nat)
  deriving Repr, DecidableEq

abbrev State := List Config

/-- Release one configuration (release list of `appLayerMeasConfig`). -/
@[req "REQ-38331-5.3.5.13.8-075" "REQ-38331-5.3.5.13.8-076" "REQ-38331-5.3.5.13.8-077"
  "REQ-38331-5.3.5.13.8-078"]
def releaseOne (s : State) (id : Nat) : State × List Action :=
  (s.filter (fun c => c.id ≠ id),
    [.forwardRelease id, .discardReports id, .releaseVariables id, .notConfigured id])

/-- A released configuration is gone. -/
theorem releaseOne_removed (s : State) (id : Nat) : ∀ c ∈ (releaseOne s id).1, c.id ≠ id := by
  intro c hc
  simp only [releaseOne, List.mem_filter, decide_eq_true_eq] at hc
  exact hc.2

/-- The fields of an entry of the add/mod list. -/
structure Entry where
  id : Nat
  container : Bool := false
  serviceType : Nat := 0
  periodicity : Option Nat := none
  bufferLevelEntries : Option Nat := none
  playoutDelayReport : Option Nat := none
  sessionStartStop : Bool := false
  ranVisible : Option Bool := none
  pause : Option Bool := none
  idleInactive : Option Bool := none
  deriving Repr, DecidableEq

/-- Forward the new or modified configuration to the upper layers. -/
@[req "REQ-38331-5.3.5.13.8-079" "REQ-38331-5.3.5.13.8-080" "REQ-38331-5.3.5.13.8-081"
  "REQ-38331-5.3.5.13.8-082"]
def forwardEntry (e : Entry) : List Action :=
  (if e.container then [.forwardContainer e.id e.serviceType] else []) ++ [.configured e.id] ++
  (if e.sessionStartStop then [.forwardSessionStartStop e.id] else []) ++
  (if e.ranVisible = some true then
    [.forwardRanVisible e.id e.serviceType e.periodicity e.bufferLevelEntries
      e.playoutDelayReport]
  else [])

/-- Release of the RAN visible configuration. -/
@[req "REQ-38331-5.3.5.13.8-083" "REQ-38331-5.3.5.13.8-084"]
def releaseRanVisible (e : Entry) : List Action :=
  if e.ranVisible = some false then [.forwardRanVisibleRelease e.id, .discardRanVisible e.id]
  else []

/-- With `pauseReporting` true: the remaining segments of a partly sent report
are submitted, submission is suspended and the unconfirmed containers are
stored. -/
@[req "REQ-38331-5.3.5.13.8-085" "REQ-38331-5.3.5.13.8-086" "REQ-38331-5.3.5.13.8-087"]
def pause (e : Entry) (partlySubmitted : Bool) (unconfirmed : List Report) (c : Config) :
    Config × List Action :=
  if e.pause = some true then
    ({ c with paused := true, stored := c.stored ++ unconfirmed },
      (if partlySubmitted then [.submitRemainingSegments c.id] else []) ++
        [.suspendSubmission c.id])
  else (c, [])

/-- A container received while the reporting is paused is stored too. -/
@[req "REQ-38331-5.3.5.13.8-087"]
def receive (r : Report) (c : Config) : Config :=
  if c.paused then { c with stored := c.stored ++ [r] } else c

/-- The position of a report in discard order: lower priority first (a
configuration without priority counts as lowest), older first among equals. -/
def discardsBefore (a b : Report) : Bool :=
  let pa := a.priority.getD 0
  let pb := b.priority.getD 0
  pa < pb || (pa == pb && a.order < b.order)

/-- The report to discard first. -/
def victim : List Report → Option Report
  | [] => none
  | r :: rs =>
    match victim rs with
    | some v => if discardsBefore v r then some v else some r
    | none => some r

/-- Discard one report when the memory reserved while the reporting is paused is
full: the lowest priority one, and the oldest among equal priorities. -/
@[req "REQ-38331-5.3.5.13.8-088" "REQ-38331-5.3.5.13.8-089"]
def discardWhenFull (paused : Bool) (capacity : Nat) (l : List Report) : List Report :=
  if !paused || l.length ≤ capacity then l
  else match victim l with
    | some v => l.erase v
    | none => l

/-- The discarded report never has a higher priority than one that stays. -/
theorem victim_minimal (l : List Report) (v : Report) (h : victim l = some v) :
    v ∈ l ∧ ∀ r ∈ l, v.priority.getD 0 ≤ r.priority.getD 0 := by
  induction l generalizing v with
  | nil => simp [victim] at h
  | cons r rs ih =>
    unfold victim at h
    split at h
    · rename_i w hw
      obtain ⟨hwm, hwmin⟩ := ih w hw
      split at h
      · rename_i hb
        cases h
        refine ⟨List.mem_cons_of_mem _ hwm, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · simp only [discardsBefore, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
            beq_iff_eq] at hb
          omega
        · exact hwmin x hx
      · rename_i hb
        cases h
        refine ⟨List.mem_cons_self, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Nat.le_refl _
        · have h1 := hwmin x hx
          have h2 : r.priority.getD 0 ≤ w.priority.getD 0 := by
            simp only [discardsBefore, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
              beq_iff_eq, not_or, not_and] at hb
            omega
          omega
    · rename_i hn
      cases h
      have : rs = [] := by
        cases rs with
        | nil => rfl
        | cons a as =>
          unfold victim at hn
          split at hn
          · split at hn <;> simp at hn
          · simp at hn
      subst this
      simp

/-- With `pauseReporting` false after a suspension: the stored containers are
submitted in order and submission resumes. -/
@[req "REQ-38331-5.3.5.13.8-090" "REQ-38331-5.3.5.13.8-091"]
def resume (e : Entry) (c : Config) : Config × List Action :=
  if e.pause = some false && c.paused then
    ({ c with paused := false, stored := [] },
      c.stored.map (fun r => .submit c.id r.order) ++ [.resumeSubmission c.id])
  else (c, [])

/-- After resuming, nothing stays stored or paused. -/
theorem resume_flushes (e : Entry) (c : Config) (he : e.pause = some false)
    (h : c.paused = true) :
    (resume e c).1.paused = false ∧ (resume e c).1.stored = [] := by
  simp [resume, he, h]

/-- What `appLayerIdleInactiveConfig` asks to keep for one configuration. -/
structure IdleSetup where
  qoeReference : Nat
  serviceType : Nat
  measurementType : Nat
  /-- The `plmn-IdentityList` of `qoe-AreaScope`, when it has one. -/
  areaPlmns : Option (List Nat) := none
  mceId : Nat := 0
  ranVisibleMetrics : List Nat := []
  priority : Option Nat := none
  deriving Repr, DecidableEq

/-- The two UE variables of one configuration. -/
structure IdleVariables where
  idle : Option (Nat × IdleSetup) := none
  plmns : List Nat := []
  deriving Repr, DecidableEq

/-- On setup the received fields are stored, and the PLMN list holds the
registered PLMN, with those of the area scope when it lists some. -/
@[req "REQ-38331-5.3.5.13.8-092" "REQ-38331-5.3.5.13.8-093" "REQ-38331-5.3.5.13.8-094"]
def setupIdle (rplmn id : Nat) (c : IdleSetup) : IdleVariables :=
  { idle := some (id, c),
    plmns := rplmn :: (c.areaPlmns.getD []).filter (· ≠ rplmn) }

theorem rplmn_listed (p i : Nat) (c : IdleSetup) : p ∈ (setupIdle p i c).plmns :=
  List.mem_cons_self

/-- `appLayerIdleInactiveConfig` set to release is released. -/
@[req "REQ-38331-5.3.5.13.8-095"]
def releaseIdle (e : Entry) (c : Config) (v : IdleVariables) : Config × IdleVariables :=
  if e.idleInactive = some false then
    ({ c with idleInactive := false }, { v with idle := none, plmns := [] })
  else (c, v)

/-! ## Examples -/

#guard discardWhenFull true 2 [⟨1, some 3⟩, ⟨2, some 1⟩, ⟨3, some 1⟩] = [⟨1, some 3⟩, ⟨3, some 1⟩]
#guard discardWhenFull true 1 [⟨5, none⟩, ⟨6, none⟩] = [⟨6, none⟩]

end FiveGLean.TS38331.AppLayerMeas
