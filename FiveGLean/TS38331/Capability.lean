/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.6.1: UE capability transfer

The content of `UECapabilityInformation`, its segmentation, and the
compilation of the candidate band combinations.
-/

namespace FiveGLean.TS38331.Capab

open FiveGLean.Spec

/-! ## Enquiry and answer (5.6.1.2, 5.6.1.3) -/

/-- Capabilities are only retrieved once AS security is active. -/
@[req "REQ-38331-5.6.1.2-001"]
def mayEnquire (securityActivated : Bool) : Bool := securityActivated

inductive Rat where
  | nr
  | eutraNr
  | eutra
  | utraFdd
  deriving Repr, DecidableEq

structure Container where
  rat : Rat
  bandCombinations : Bool := false
  featureSets : Bool := false
  featureSetCombinations : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-38331-5.6.1.3-002" "REQ-38331-5.6.1.3-003" "REQ-38331-5.6.1.3-004"
  "REQ-38331-5.6.1.3-005"]
def container : Rat → Container
  | .nr => ⟨.nr, true, true, true⟩
  | .eutraNr => ⟨.eutraNr, true, false, true⟩
  | .eutra => ⟨.eutra, false, false, false⟩
  | .utraFdd => ⟨.utraFdd, false, false, false⟩

/-- One container per RAT asked for, in the order asked. -/
@[req "REQ-38331-5.6.1.3-001" "REQ-38331-5.6.1.3-006" "REQ-38331-5.6.1.3-007"]
def containers (asked : List Rat) (supported : Rat → Bool) : List Container :=
  (asked.filter supported).map container

theorem containers_answer_enquiry (a : List Rat) (s : Rat → Bool) :
    ∀ c ∈ containers a s, c.rat ∈ a ∧ s c.rat = true := by
  intro c hc
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
  have h := List.mem_filter.mp hr
  have : (container r).rat = r := by cases r <;> rfl
  rw [this]
  exact h

inductive Transfer where
  | single
  | segmented (maxSegments : Nat)
  /-- Too large and segmentation not enabled: handled by 5.7.7 rules. -/
  | notPossible
  deriving Repr, DecidableEq

/-- Segmentation into at most 16 parts, or into the number that
`rrc-MaxCapaSegAllowed` gives. -/
@[req "REQ-38331-5.6.1.3-008" "REQ-38331-5.6.1.3-009" "REQ-38331-5.6.1.3-010"
  "REQ-38331-5.6.1.3-011"]
def transfer (size maxSdu : Nat) (segAllowed : Bool) (maxCapaSeg : Option Nat) : Transfer :=
  if size ≤ maxSdu then .single
  else if segAllowed then .segmented 16
  else match maxCapaSeg with
    | some n => .segmented n
    | none => .notPossible

@[req "REQ-38331-5.6.1.3-012"]
theorem fitting_message_sent_whole (s m : Nat) (a : Bool) (n : Option Nat) (h : s ≤ m) :
    transfer s m a n = .single := by
  simp [transfer, h]

/-! ## Band combinations (5.6.1.4) -/

structure BandCombination where
  bands : List Nat
  nrOnly : Bool := true
  maxBandwidth : Nat := 0
  featureSet : Nat := 0
  deriving Repr, DecidableEq

structure Filter where
  bandList : List Nat
  maxBandwidth : Option Nat := none
  omitNrOnly : Bool := false
  deriving Repr, DecidableEq

/-- A frequency band list given to a network that only wants the `eutra`
capabilities is ignored: all supported bands count. -/
@[req "REQ-38331-5.6.1.4-003" "REQ-38331-5.6.1.4-004"]
def effectiveBandList (ignoreReceived : Bool) (received supported : List Nat) : List Nat :=
  if ignoreReceived then supported else received

def withinLimits (f : Filter) (c : BandCombination) : Bool :=
  c.bands.all f.bandList.contains && f.maxBandwidth.all (c.maxBandwidth ≤ ·)
    && !(f.omitNrOnly && c.nrOnly)

/-- The priority of a combination: the position of its best band in the
filter's list. -/
def priority (f : Filter) (c : BandCombination) : Nat :=
  (f.bandList.findIdx? c.bands.contains).getD f.bandList.length

/-- The candidates: the combinations within the filter, those with the first
listed band first. -/
@[req "REQ-38331-5.6.1.4-002" "REQ-38331-5.6.1.4-005" "REQ-38331-5.6.1.4-006"]
def candidates (f : Filter) (supported : List BandCombination) : List BandCombination :=
  (supported.filter (withinLimits f)).mergeSort fun a b => priority f a ≤ priority f b

theorem candidates_are_supported_and_allowed (f : Filter) (s : List BandCombination) :
    ∀ c, c ∈ candidates f s ↔ c ∈ s ∧ withinLimits f c = true := by
  intro c
  unfold candidates
  rw [(List.mergeSort_perm _ _).mem_iff, List.mem_filter]

theorem candidates_bands_requested (f : Filter) (s : List BandCombination) :
    ∀ c ∈ candidates f s, ∀ b ∈ c.bands, b ∈ f.bandList := by
  intro c hc b hb
  have h := ((candidates_are_supported_and_allowed f s c).mp hc).2
  simp only [withinLimits, Bool.and_eq_true, List.all_eq_true] at h
  simpa using h.1.1 b hb

theorem candidates_by_priority (f : Filter) (s : List BandCombination) :
    (candidates f s).Pairwise fun a b => priority f a ≤ priority f b := by
  have := List.pairwise_mergeSort (le := fun a b => decide (priority f a ≤ priority f b))
    (fun a b c h₁ h₂ => by simp at h₁ h₂ ⊢; omega)
    (fun a b => by simp; omega) (s.filter (withinLimits f))
  exact this.imp fun h => by simpa using h

/-- The feature sets carried are those the candidate combinations refer to,
so that the identifiers agree across the containers. -/
@[req "REQ-38331-5.6.1.4-001" "REQ-38331-5.6.1.4-007" "REQ-38331-5.6.1.4-008"]
def featureSetsIncluded (f : Filter) (s : List BandCombination) : List Nat :=
  (candidates f s).map (·.featureSet) |>.eraseDups

#guard (candidates { bandList := [78, 1] } [⟨[1], true, 0, 0⟩, ⟨[1, 78], true, 0, 1⟩,
  ⟨[3], true, 0, 2⟩]).map (·.featureSet) = [1, 0]

end FiveGLean.TS38331.Capab
