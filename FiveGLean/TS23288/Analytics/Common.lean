/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23288.Basics

/-!
# TS 23.288 clause 6: what the analytics requests have in common

Every analytics of clauses 6.3 to 6.23 lists the parameters a consumer may give: a
target, filters, a period, a preferred accuracy, an ordering, a maximum number of
objects and, for subscriptions, a notification correlation identifier, a notification
target address and reporting thresholds. This module holds the shared shape of a
request, the checks that do not depend on the analytics, and the ordering and
limiting of output lists.
-/

namespace FiveGLean.TS23288

open FiveGLean.Spec

/-- "ascending" or "descending". -/
inductive Direction where
  | ascending
  | descending
  deriving DecidableEq, Repr

/-- An analytics request or subscription. -/
structure Request where
  target : Target
  period : Period
  /-- List of TAs or cells (the Area of Interest). -/
  areas : List String := []
  snssais : List String := []
  dnns : List String := []
  appIds : List String := []
  /-- Requested analytics subsets. -/
  subsets : List String := []
  /-- Preferred level of accuracy, then per subset. -/
  accuracy : Option Nat := none
  subsetAccuracy : List (String × Nat) := []
  /-- Ordering criterion and direction. -/
  order : Option (String × Direction) := none
  maxObjects : Option Nat := none
  maxSupis : Option Nat := none
  spatialGranularity : Option Nat := none
  temporalGranularity : Option Nat := none
  thresholds : List Nat := []
  subscription : Bool := false
  correlationId : Option String := none
  notificationAddress : Option String := none
  deriving DecidableEq, Repr

namespace Request

/-- A subscription carries a notification correlation identifier and a notification
target address. -/
def notificationOk (r : Request) : Bool :=
  !r.subscription || (r.correlationId.isSome && r.notificationAddress.isSome)

/-- Reporting thresholds apply only to subscriptions. -/
def thresholdsOk (r : Request) : Bool := r.subscription || r.thresholds.isEmpty

/-- The ordering criterion, if any, is one of the criteria of the analytics. -/
def orderOk (criteria : List String) (r : Request) : Bool :=
  match r.order with
  | none => true
  | some (c, _) => criteria.contains c

/-- A preferred accuracy may be given for a subset only if the subset is requested
(or no subset is singled out). -/
def subsetAccuracyOk (r : Request) : Bool :=
  r.subsets.isEmpty || r.subsetAccuracy.all (fun p => r.subsets.contains p.1)

/-- The checks common to all analytics. -/
def common (criteria : List String) (r : Request) : Bool :=
  r.notificationOk && r.thresholdsOk && orderOk criteria r && r.subsetAccuracyOk

theorem common_notification {criteria r} (h : common criteria r = true)
    (hs : r.subscription = true) :
    r.correlationId.isSome = true ∧ r.notificationAddress.isSome = true := by
  simp only [common, notificationOk, hs, Bool.and_eq_true, Bool.not_true, Bool.false_or] at h
  exact h.1.1.1

theorem common_thresholds {criteria r} (h : common criteria r = true)
    (hs : r.subscription = false) : r.thresholds = [] := by
  simp only [common, thresholdsOk, hs, Bool.and_eq_true, Bool.false_or,
    List.isEmpty_iff] at h
  exact h.1.1.2

theorem common_order {criteria r c d} (h : common criteria r = true)
    (ho : r.order = some (c, d)) : c ∈ criteria := by
  simp only [common, orderOk, ho, Bool.and_eq_true] at h
  simpa using h.1.2

end Request

/-! ## Ordering and limiting of output lists -/

/-- The comparison used to order an output list by a numeric key. -/
def byKey {α} (key : α → Nat) : Direction → α → α → Bool
  | .ascending, a, b => key a ≤ key b
  | .descending, a, b => key b ≤ key a

/-- An output list ordered by a numeric key. -/
def orderBy {α} (key : α → Nat) (d : Direction) (l : List α) : List α :=
  l.mergeSort (byKey key d)

/-- At most `maxObjects` entries, if a maximum was given. -/
def limitObjects {α} (maxObjects : Option Nat) (l : List α) : List α :=
  match maxObjects with
  | none => l
  | some n => l.take n

theorem limitObjects_length_le {α} (n : Nat) (l : List α) :
    (limitObjects (some n) l).length ≤ n := by
  simp only [limitObjects, List.length_take]
  exact Nat.min_le_left _ _

theorem limitObjects_sublist {α} (n : Option Nat) (l : List α) :
    (limitObjects n l).Sublist l := by
  cases n with
  | none => exact List.Sublist.refl _
  | some n => exact List.take_sublist _ _

theorem orderBy_perm {α} (key : α → Nat) (d : Direction) (l : List α) :
    (orderBy key d l).Perm l :=
  List.mergeSort_perm _ _

theorem orderBy_sorted {α} (key : α → Nat) (d : Direction) (l : List α) :
    (orderBy key d l).Pairwise (fun a b => byKey key d a b = true) := by
  apply List.pairwise_mergeSort
  · intro a b c h₁ h₂
    cases d <;> simp only [byKey, decide_eq_true_eq] at h₁ h₂ ⊢ <;> omega
  · intro a b
    cases d <;> simp only [byKey, Bool.or_eq_true, decide_eq_true_eq] <;> omega

/-- After ordering by decreasing key and cutting the list, no dropped entry has a
larger key than a kept one: a size limit drops the least probable entries. -/
theorem dropped_le_kept {α} (key : α → Nat) (n : Nat) (l : List α) (a b : α)
    (ha : a ∈ (orderBy key .descending l).take n)
    (hb : b ∈ (orderBy key .descending l).drop n) : key b ≤ key a := by
  have h := orderBy_sorted key .descending l
  rw [← List.take_append_drop n (orderBy key .descending l)] at h
  simpa [byKey] using (List.pairwise_append.mp h).2.2 a ha b hb

/-- The entry with the largest key. -/
def bestBy {α} (key : α → Nat) (l : List α) : Option α := (orderBy key .descending l).head?

theorem bestBy_mem {α} (key : α → Nat) (l : List α) (b : α) (h : bestBy key l = some b) :
    b ∈ l :=
  (orderBy_perm key .descending l).mem_iff.mp (List.mem_of_head? h)

theorem bestBy_max {α} (key : α → Nat) (l : List α) (b : α) (h : bestBy key l = some b) :
    ∀ a ∈ l, key a ≤ key b := by
  intro a ha
  have hs := orderBy_sorted key .descending l
  have ha' := (orderBy_perm key .descending l).mem_iff.mpr ha
  unfold bestBy at h
  cases ho : orderBy key .descending l with
  | nil => simp [ho] at h
  | cons x xs =>
    rw [ho] at h hs ha'
    cases h
    rcases List.mem_cons.mp ha' with rfl | hx
    · exact Nat.le_refl _
    · simpa [byKey] using (List.pairwise_cons.mp hs).1 a hx

end FiveGLean.TS23288
