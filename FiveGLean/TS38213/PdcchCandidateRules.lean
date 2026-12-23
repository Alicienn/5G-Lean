/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.213 clause 10: which PDCCH candidates are monitored

Rules on the spans and slot groups of monitoring, and the resource elements that a candidate
may not overlap.
-/

namespace FiveGLean.TS38213.PdcchCandidateRules

/-- A PDCCH reception may be two candidates of linked search space sets; it includes both even
when the UE need not monitor one of them. -/
@[req "REQ-38213-10-006" "REQ-38213-10-010"]
def receptionCandidates (first : Nat) (linked : Option Nat) : List Nat :=
  first :: linked.toList

theorem receptionCandidates_linked (a b : Nat) : receptionCandidates a (some b) = [a, b] := rfl

/-- With SCS `μ ≤ 3` the limits are per slot; with `μ ∈ {5, 6}` per group of `X_s` slots, with
the combination `(4, 1)` for `μ = 5` and `(8, 1)` for `μ = 6` by default. -/
@[req "REQ-38213-10-017" "REQ-38213-10-018"]
def defaultCombination (mu : Nat) : Option (Nat × Nat) :=
  if mu ≤ 3 then none else if mu = 5 then some (4, 1) else if mu = 6 then some (8, 1) else none

/-- SCS `μ = 6` is not monitored before dedicated parameters. -/
@[req "REQ-38213-10-019"]
def monitorsMu (mu : Nat) (dedicated : Bool) : Bool := mu != 6 || dedicated

/-- With several combinations that a configuration satisfies, the one of the largest maxima is
used. `combos` are `(X, Y, maxima)`; `gap` is the smallest separation of the configuration. -/
@[req "REQ-38213-10-025" "REQ-38213-10-026" "REQ-38213-10-033"]
def pickCombination (gap : Nat) (combos : List (Nat × Nat × Nat)) : Option (Nat × Nat × Nat) :=
  (combos.filter fun c => c.1 ≤ gap).foldl
    (fun best c => match best with
      | none => some c
      | some b => if b.2.2 < c.2.2 then some c else some b) none

theorem pickCombination_fits (gap : Nat) (l : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat)
    (h : pickCombination gap l = some c) : c.1 ≤ gap := by
  unfold pickCombination at h
  have : ∀ (l' : List (Nat × Nat × Nat)) (init : Option (Nat × Nat × Nat)),
      (∀ x ∈ l', x.1 ≤ gap) → (∀ x, init = some x → x.1 ≤ gap) →
      l'.foldl (fun best c => match best with
        | none => some c
        | some b => if b.2.2 < c.2.2 then some c else some b) init = some c → c.1 ≤ gap := by
    intro l'
    induction l' with
    | nil => intro init _ hi hc; exact hi c (by simpa using hc)
    | cons a t ih =>
      intro init hm hi hc
      simp only [List.foldl_cons] at hc
      refine ih _ (fun x hx => hm x (List.mem_cons_of_mem _ hx)) (fun x hx => ?_) hc
      have ha := hm a (List.mem_cons_self ..)
      cases init with
      | none => simp only at hx; injection hx with hx; exact hx ▸ ha
      | some b =>
        simp only at hx
        split at hx
        · injection hx with hx; exact hx ▸ ha
        · injection hx with hx; exact hx ▸ hi b rfl
  exact this _ none (fun x hx => by
    have := (List.mem_filter.1 hx).2
    simpa using this) (by simp) h

/-- Which search spaces may be anywhere in the `Y_s` slots and which in all `X_s` slots. -/
@[req "REQ-38213-10-031"]
def slotAllowed (dedicatedKind : Bool) (ys xs slot : Nat) : Bool :=
  if dedicatedKind then slot < ys else slot < xs

/-- Candidates and CCEs of a combination count all search space sets within the `X_s` slots;
a capability is the pair of maxima. -/
@[req "REQ-38213-10-032" "REQ-38213-10-034"]
structure Capability where
  candidates : Nat
  cces : Nat
  deriving Repr, DecidableEq

def Capability.covers (c : Capability) (candidates cces : Nat) : Bool :=
  candidates ≤ c.candidates && cces ≤ c.cces

/-! ### Overlap with SS/PBCH blocks and LTE CRS -/

/-- A candidate is not monitored when it overlaps an SS/PBCH block announced in SIB1 or
OD-SIB1 (without the dedicated list) and the UE does not monitor Type0. -/
@[req "REQ-38213-10-035" "REQ-38213-10-036" "REQ-38213-10-037" "REQ-38213-10-038"]
def blockedBySib1Ssb (sib1Only type0 overlaps : Bool) : Bool := sib1Only && !type0 && overlaps

/-- The same with the list of `ServingCellConfigCommon`. -/
@[req "REQ-38213-10-040" "REQ-38213-10-041" "REQ-38213-10-042" "REQ-38213-10-043"]
def blockedByDedicatedSsb (received type0 overlaps : Bool) : Bool := received && !type0 && overlaps

/-- On-demand (second) SS/PBCH blocks also block candidates. -/
@[req "REQ-38213-10-045" "REQ-38213-10-046" "REQ-38213-10-047"]
def blockedBySecondSsb (indicated overlaps : Bool) : Bool := indicated && overlaps

/-- SS/PBCH blocks of an additional PCI block candidates whose CORESET is quasi co-located with
a reference signal of that PCI. -/
@[req "REQ-38213-10-049" "REQ-38213-10-050" "REQ-38213-10-051"]
def blockedByAdditionalPci (samePci overlaps : Bool) : Bool := samePci && overlaps

/-- A CSS candidate (Type0 to Type2A) need not be monitored when the TCI state is not of the
serving cell's PCI. -/
@[req "REQ-38213-10-053"]
def cssRequired (tciOfServingPci : Bool) : Bool := tciOfServingPci

/-- With Type0 occasions of clause 13 the UE may assume no SS/PBCH block in the REs used. -/
@[req "REQ-38213-10-054"]
def assumesNoSsbInCandidate (type0Clause13 : Bool) : Bool := type0Clause13

/-! ### Cell sets for the capability -/

/-- The serving cells of the first set have no or one `coresetPoolIndex` value, those of the
second set two. -/
@[req "REQ-38213-10-060" "REQ-38213-10-061" "REQ-38213-10-062"]
def cellSets (poolValues : List Nat) : Nat × Nat :=
  ((poolValues.filter (· < 2)).length, (poolValues.filter (· == 2)).length)

theorem cellSets_total (l : List Nat) (h : ∀ v ∈ l, v ≤ 2) :
    (cellSets l).1 + (cellSets l).2 = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ht := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    have ha := h a (List.mem_cons_self ..)
    simp only [cellSets, List.filter_cons, List.length_cons] at ht ⊢
    by_cases h2 : a < 2
    · have : (a == 2) = false := by simp; omega
      simp [h2, this]
      omega
    · have : a = 2 := by omega
      subst this
      simp
      omega

end FiveGLean.TS38213.PdcchCandidateRules
