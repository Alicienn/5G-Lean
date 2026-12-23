/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.6.1.4: band combinations of the UE capability

Fallback combinations leave the candidate list, the lists of supported
combinations are filled from it in order, and the filters used are reported
back.
-/

namespace FiveGLean.TS38331.CapabilityBands

open FiveGLean.Spec

structure Combination where
  bands : List Nat
  nrOnly : Bool := true
  ulTxSwitch : Bool := false
  featureSetCombination : Nat := 0
  deriving Repr, DecidableEq

/-- A combination that is a fallback of another candidate with the same
capabilities, obtained by releasing an SCell or uplink. -/
def fallbackOf (a b : Combination) : Bool :=
  a.featureSetCombination == b.featureSetCombination && a.bands.length < b.bands.length &&
    a.bands.all b.bands.contains

@[req "REQ-38331-5.6.1.4-009"]
def dropFallbacks (candidates : List Combination) : List Combination :=
  candidates.filter fun c => !candidates.any (fallbackOf c)

theorem remaining_are_not_fallbacks (cs : List Combination) :
    ∀ c ∈ dropFallbacks cs, ∀ d ∈ cs, fallbackOf c d = false := by
  intro c hc d hd
  have p := (List.mem_filter.mp hc).2
  simp only [Bool.not_eq_true', List.any_eq_false] at p
  simpa using p d hd

/-- As many candidates as fit, from the first. -/
def fill (capacity : Nat) (candidates : List Combination) : List Combination :=
  candidates.take capacity

structure Request where
  capacity : Nat
  srsSwitching : Bool := false
  srsCarrierSwitchingSupported : Bool := false
  ulTxSwitch : Bool := false
  deriving Repr, DecidableEq

structure Container where
  bands : List Combination := []
  txSwitchBands : List Combination := []
  srsSwitchingTimes : Bool := false
  srsRequested : Bool := false
  featureSetCombinations : List Nat := []
  deriving Repr, DecidableEq

def referenced (cs : List Combination) : List Nat := (cs.map (·.featureSetCombination)).eraseDups

/-- The NR container takes NR-only combinations, the MR-DC one the E-UTRA-NR
ones. -/
def container (nr : Bool) (r : Request) (candidates : List Combination) : Container :=
  let own := candidates.filter (·.nrOnly == nr)
  let main := fill r.capacity own
  let switching := if r.ulTxSwitch then fill r.capacity (own.filter (·.ulTxSwitch)) else []
  { bands := main, txSwitchBands := switching,
    srsSwitchingTimes := r.srsSwitching && r.srsCarrierSwitchingSupported,
    srsRequested := r.srsSwitching,
    featureSetCombinations := referenced (main ++ switching) }

@[req "REQ-38331-5.6.1.4-010" "REQ-38331-5.6.1.4-011" "REQ-38331-5.6.1.4-012"
  "REQ-38331-5.6.1.4-013"]
def nrContainer (r : Request) (candidates : List Combination) : Container :=
  container true r candidates

@[req "REQ-38331-5.6.1.4-015" "REQ-38331-5.6.1.4-016" "REQ-38331-5.6.1.4-017"
  "REQ-38331-5.6.1.4-018"]
theorem nr_tx_switch_contents (r : Request) (cs : List Combination) (h : r.ulTxSwitch = true) :
    (nrContainer r cs).txSwitchBands =
      fill r.capacity ((cs.filter (·.nrOnly == true)).filter (·.ulTxSwitch)) ∧
    (nrContainer r cs).srsSwitchingTimes = (r.srsSwitching && r.srsCarrierSwitchingSupported) ∧
    (nrContainer r cs).srsRequested = r.srsSwitching ∧
    (nrContainer r cs).featureSetCombinations =
      referenced ((nrContainer r cs).bands ++ (nrContainer r cs).txSwitchBands) := by
  simp [nrContainer, container, h]

theorem tx_switch_list_only_capable (r : Request) (cs : List Combination) :
    ∀ c ∈ (nrContainer r cs).txSwitchBands, c.ulTxSwitch = true := by
  intro c h
  simp only [nrContainer, container, fill] at h
  split at h
  · exact (List.mem_filter.mp (List.mem_of_mem_take h)).2
  · simp at h

@[req "REQ-38331-5.6.1.4-020" "REQ-38331-5.6.1.4-021" "REQ-38331-5.6.1.4-022"
  "REQ-38331-5.6.1.4-023"]
def mrdcContainer (r : Request) (candidates : List Combination) : Container :=
  container false r candidates

@[req "REQ-38331-5.6.1.4-024" "REQ-38331-5.6.1.4-025" "REQ-38331-5.6.1.4-026"
  "REQ-38331-5.6.1.4-027"]
theorem mrdc_tx_switch_contents (r : Request) (cs : List Combination) (h : r.ulTxSwitch = true) :
    (mrdcContainer r cs).txSwitchBands =
      fill r.capacity ((cs.filter (·.nrOnly == false)).filter (·.ulTxSwitch)) ∧
    (mrdcContainer r cs).srsSwitchingTimes = (r.srsSwitching && r.srsCarrierSwitchingSupported) ∧
    (mrdcContainer r cs).srsRequested = r.srsSwitching ∧
    (mrdcContainer r cs).featureSetCombinations =
      referenced ((mrdcContainer r cs).bands ++ (mrdcContainer r cs).txSwitchBands) := by
  simp [mrdcContainer, container, h]

theorem mrdc_has_no_nr_only (r : Request) (cs : List Combination) :
    ∀ c ∈ (mrdcContainer r cs).bands, c.nrOnly = false := by
  intro c h
  simp only [mrdcContainer, container, fill] at h
  have := (List.mem_filter.mp (List.mem_of_mem_take h)).2
  simpa using this

/-- Candidate feature set combinations leave out rows with the same or lower
capabilities. -/
@[req "REQ-38331-5.6.1.4-014" "REQ-38331-5.6.1.4-028"]
def candidateFeatureSetCombinations (dominated : Nat → Bool) (candidates : List Combination) :
    List Nat :=
  (referenced candidates).filter (!dominated ·)

@[req "REQ-38331-5.6.1.4-019"]
def sidelinkRequested (sidelinkRequest : Bool) : Bool := sidelinkRequest

structure Filters where
  ignoreFiltering : Bool := false
  supported : List Nat := []
  received : List Nat := []
  nr : Bool := true
  eutraNrOnly : Bool := false
  enquiryExt : Option String := none
  deriving Repr, DecidableEq

/-- The filter applied: all supported bands for an eRedCap UE ignoring the
filter, else the received one; absent for NR under `eutra-nr-only`. -/
@[req "REQ-38331-5.6.1.4-029" "REQ-38331-5.6.1.4-030"]
def appliedFilter (f : Filters) : Option (List Nat) :=
  if f.nr && f.eutraNrOnly then none
  else some (if f.ignoreFiltering then f.supported else f.received)

@[req "REQ-38331-5.6.1.4-031"]
def receivedFilters (f : Filters) : Option String := f.enquiryExt

/-! ## Examples -/

#guard dropFallbacks [{ bands := [1] }, { bands := [1, 3] }] = [{ bands := [1, 3] }]
#guard (nrContainer { capacity := 1 } [{ bands := [78] }, { bands := [1] }]).bands.length = 1
#guard appliedFilter { eutraNrOnly := true } = none

end FiveGLean.TS38331.CapabilityBands
