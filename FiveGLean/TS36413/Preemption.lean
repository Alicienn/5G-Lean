/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36413.Erab

/-!
# Allocation and retention priority, pre-emption (clause 8.2.1.2)

`allocate` decides the admission of one E-RAB against a capacity: when the resources do not
suffice and the request may trigger pre-emption, pre-emptable E-RABs of strictly lower priority
are released in ascending order of priority. The amount of resources of an E-RAB and the
capacity are parameters; the specification leaves the extent of pre-emption to the operator.
-/

namespace FiveGLean.TS36413

open FiveGLean.TS23401 (Arp mayPreempt)

/-- Priority level 15 is "no priority": whatever the two indicators say, the E-RAB shall not
trigger pre-emption and is not pre-emptable. -/
@[req "REQ-36413-8.2.1.2-026" "REQ-36413-8.2.1.2-027" "REQ-36413-9.2.1.60-001"]
def effectiveArp (a : Arp) : Arp :=
  if a.level = 15 then { a with preemptCap := false, preemptVuln := false } else a

/-- Priority level 0 is a logical error. -/
@[req "REQ-36413-9.2.1.60-002"]
def arpLogicalError (a : Arp) : Bool := a.level == 0

theorem effectiveArp_level (a : Arp) : (effectiveArp a).level = a.level := by
  unfold effectiveArp
  split <;> rfl

/-- An E-RAB with its priority and the resources it occupies. -/
structure Occupant where
  id : ErabId
  /-- The last received priority level and pre-emption indicators. -/
  arp : Arp
  size : Nat
  deriving DecidableEq, Repr

/-- The E-RABs that `req` may pre-empt, of this UE or of others: pre-emptable and of strictly
lower priority. -/
@[req "REQ-36413-8.2.1.2-022" "REQ-36413-8.2.1.2-024"
  "REQ-36413-8.2.1.2-025" "REQ-36413-8.2.1.2-030"]
def preemptable (req : Arp) (table : List Occupant) : List Occupant :=
  table.filter fun o => mayPreempt (effectiveArp req) (effectiveArp o.arp)

/-- Candidates in ascending order of priority: the largest level (lowest priority) first. -/
@[req "REQ-36413-8.2.1.2-029"]
def candidates (req : Arp) (table : List Occupant) : List Occupant :=
  (preemptable req table).mergeSort fun a b => decide (b.arp.level ≤ a.arp.level)

/-- The sum of the sizes. -/
def used (l : List Occupant) : Nat := (l.map (·.size)).sum

/-- The shortest prefix of the candidates that frees at least `need`, or all of them. -/
def takeFor : Nat → List Occupant → List Occupant
  | 0, _ => []
  | _, [] => []
  | need + 1, o :: l => o :: takeFor (need + 1 - o.size) l

theorem takeFor_prefix (need : Nat) (l : List Occupant) : takeFor need l <+: l := by
  induction l generalizing need with
  | nil => cases need <;> simp [takeFor]
  | cons o t ih =>
    cases need with
    | zero => simp [takeFor]
    | succ n => simpa [takeFor, List.cons_prefix_cons] using ih (n + 1 - o.size)

/-- The admission decision: the pre-empted E-RABs when the request is admitted, `none` when it
is refused. -/
@[req "REQ-36413-8.2.1.2-016" "REQ-36413-8.2.1.2-017"
  "REQ-36413-8.2.1.2-018" "REQ-36413-8.2.1.2-019"]
def allocate (capacity : Nat) (table : List Occupant) (req : Arp) (size : Nat) :
    Option (List Occupant) :=
  if used table + size ≤ capacity then some []
  else
    let victims := takeFor (used table + size - capacity) (candidates req table)
    if used table + size - capacity ≤ used victims then some victims else none

theorem victims_sub {capacity table req size v} (h : allocate capacity table req size = some v) :
    v <+: candidates req table := by
  unfold allocate at h
  split at h
  · cases h; exact List.nil_prefix
  · simp only at h
    split at h
    · cases h; exact takeFor_prefix _ _
    · simp at h

/-- Only pre-emptable E-RABs of strictly lower priority are pre-empted, and only on behalf of a
request that may trigger pre-emption. -/
@[req "REQ-36413-8.2.1.2-020" "REQ-36413-8.2.1.2-021"
  "REQ-36413-8.2.1.2-028" "REQ-36413-8.2.1.2-029"]
theorem victims_allowed {capacity table req size v} (h : allocate capacity table req size = some v)
    (o : Occupant) (ho : o ∈ v) :
    o ∈ table ∧ (effectiveArp req).preemptCap = true ∧ (effectiveArp o.arp).preemptVuln = true ∧
      req.level < o.arp.level := by
  have hc : o ∈ candidates req table := (victims_sub h).subset ho
  unfold candidates at hc
  rw [List.mem_mergeSort] at hc
  simp only [preemptable, List.mem_filter, mayPreempt, Bool.and_eq_true, decide_eq_true_eq,
    effectiveArp_level] at hc
  exact ⟨hc.1, hc.2.1.1, hc.2.1.2, hc.2.2⟩

/-- The E-RABs are pre-empted in ascending order of priority. -/
theorem victims_ascending {capacity table req size v}
    (h : allocate capacity table req size = some v) :
    v.Pairwise fun a b => b.arp.level ≤ a.arp.level := by
  have hs : (candidates req table).Pairwise fun a b => decide (b.arp.level ≤ a.arp.level) = true :=
    List.pairwise_mergeSort
      (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _
  exact (hs.sublist (victims_sub h).sublist).imp (fun h => of_decide_eq_true h)

/-- A request that shall not trigger pre-emption, or that has "no priority", pre-empts
nothing. -/
@[req "REQ-36413-8.2.1.2-023"]
theorem no_capability_no_preemption {capacity table req size v}
    (hc : (effectiveArp req).preemptCap = false) (h : allocate capacity table req size = some v) :
    v = [] := by
  cases v with
  | nil => rfl
  | cons o t =>
    have := (victims_allowed h o (List.mem_cons_self ..)).2.1
    simp [hc] at this

/-- Without pre-emption the request is admitted only when it fits. -/
theorem admitted_without_preemption {capacity table req size}
    (hc : (effectiveArp req).preemptCap = false)
    (h : (allocate capacity table req size).isSome) : used table + size ≤ capacity := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  have hn := no_capability_no_preemption hc hv
  unfold allocate at hv
  split at hv
  · assumption
  · simp only at hv
    split at hv
    · rename_i h1 h2
      cases hv
      rw [hn] at h2
      simp only [used, List.map_nil, List.sum_nil] at h1 h2 ⊢
      omega
    · simp at hv

end FiveGLean.TS36413
