/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.6.1.4: band combinations of the UE capability

The filter gives the candidate band combinations, fallbacks leave the list, the
lists of supported combinations and feature sets are filled from it for the
requested RAT type, and the filters used are reported back.
-/

namespace FiveGLean.TS38331.CapabilityBands

open FiveGLean.Spec

inductive Rat where
  | nr
  | eutraNr
  | eutra
  deriving Repr, DecidableEq

/-- The parameters of one band of a combination. -/
structure BandParams where
  band : Nat
  uplink : Bool := true
  bandwidthDl : Nat := 0
  bandwidthUl : Nat := 0
  carriersDl : Nat := 0
  carriersUl : Nat := 0
  /-- `ca-BandwidthClass` for E-UTRA, in order. -/
  classDl : Nat := 0
  classUl : Nat := 0
  deriving Repr, DecidableEq

structure Combination where
  carriers : List BandParams
  nrOnly : Bool := true
  ulTxSwitch : Bool := false
  featureSetCombination : Nat := 0
  deriving Repr, DecidableEq

/-- The maxima of `capabilityRequestFilterCommon`, each only if received. -/
structure Limits where
  bandwidthDl : Option Nat := none
  bandwidthUl : Option Nat := none
  carriersDl : Option Nat := none
  carriersUl : Option Nat := none
  classDl : Option Nat := none
  classUl : Option Nat := none
  deriving Repr, DecidableEq

/-- A row of a feature set combination: the feature sets it refers to and
what it can do. -/
structure FsRow where
  featureSets : List Nat
  capability : List Nat
  deriving Repr, DecidableEq

structure Enquiry where
  /-- `frequencyBandListFilter`. -/
  bandList : List Nat
  limits : Limits := {}
  eutraNrOnly : Bool := false
  srsSwitchingTimeRequest : Bool := false
  uplinkTxSwitchRequest : Bool := false
  sidelinkRequest : Bool := false
  enquiryExt : Option Nat := none
  deriving Repr, DecidableEq

structure Ue where
  supported : List Combination
  allBands : List Nat := []
  /-- An eRedCap UE supporting `eRedCapIgnoreCapabilityFiltering`. -/
  ignoresFiltering : Bool := false
  srsCarrierSwitching : Bool := false
  /-- How many entries a list can take. -/
  capacity : Nat := 1024
  /-- Rows of the feature set combinations, with their identity. -/
  rows : List (Nat × FsRow) := []
  /-- Feature sets above the requested maxima, and whether the UE leaves them
  out. -/
  exceeding : List Nat := []
  leavesOutExceeding : Bool := false
  deriving Repr

/-- The band list in force. -/
@[req "REQ-38331-5.6.1.4-003" "REQ-38331-5.6.1.4-004"]
def bandList (u : Ue) (e : Enquiry) : List Nat :=
  if u.ignoresFiltering then u.allBands else e.bandList

def bandWithin (l : Limits) (b : BandParams) : Bool :=
  l.bandwidthDl.all (b.bandwidthDl ≤ ·) && l.bandwidthUl.all (b.bandwidthUl ≤ ·)
    && l.carriersDl.all (b.carriersDl ≤ ·) && l.carriersUl.all (b.carriersUl ≤ ·)
    && l.classDl.all (b.classDl ≤ ·) && l.classUl.all (b.classUl ≤ ·)

def withinLimits (list : List Nat) (l : Limits) (c : Combination) : Bool :=
  c.carriers.all fun b => list.contains b.band && bandWithin l b

/-- The position in the band list of the best band of a combination. -/
def priority (list : List Nat) (c : Combination) : Nat :=
  (list.findIdx? fun f => c.carriers.any (·.band == f)).getD list.length

/-- The candidates: only listed bands, each within the maxima, those with an
earlier listed band first. -/
@[req "REQ-38331-5.6.1.4-005"]
def compileCandidates (list : List Nat) (l : Limits) (supported : List Combination) :
    List Combination :=
  (supported.filter (withinLimits list l)).mergeSort fun a b => priority list a ≤ priority list b

theorem candidates_are_supported_and_allowed (list : List Nat) (l : Limits)
    (s : List Combination) :
    ∀ c, c ∈ compileCandidates list l s ↔ c ∈ s ∧ withinLimits list l c = true := by
  intro c
  simp [compileCandidates]

theorem candidates_by_priority (list : List Nat) (l : Limits) (s : List Combination) :
    (compileCandidates list l s).Pairwise fun a b => priority list a ≤ priority list b := by
  have h := List.pairwise_mergeSort (le := fun a b => priority list a ≤ priority list b)
    (fun a b c h₁ h₂ => by simp only [decide_eq_true_eq] at h₁ h₂ ⊢; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    (s.filter (withinLimits list l))
  exact h.imp fun h => by simpa using h

/-- NR-only combinations leave for `eutra-nr-only` or the `eutra` RAT type. -/
@[req "REQ-38331-5.6.1.4-006"]
def removeNrOnly (rat : Rat) (eutraNrOnly : Bool) (cs : List Combination) : List Combination :=
  if eutraNrOnly || rat == .eutra then cs.filter (!·.nrOnly) else cs

/-- `a` is `b` with some SCells or uplinks released. -/
def releasedFrom : List BandParams → List BandParams → Bool
  | a, [] => a.isEmpty
  | [], _ :: _ => true
  | x :: xs, y :: ys =>
    (x.band == y.band && (!x.uplink || y.uplink) && releasedFrom xs ys)
      || releasedFrom (x :: xs) ys

def fallbackOf (a b : Combination) : Bool :=
  a.carriers != b.carriers && releasedFrom a.carriers b.carriers
    && a.featureSetCombination == b.featureSetCombination

/-- Fallbacks with the same capabilities of another candidate leave the list. -/
@[req "REQ-38331-5.6.1.4-009"]
def dropFallbacks (candidates : List Combination) : List Combination :=
  candidates.filter fun c => !candidates.any (fallbackOf c)

theorem remaining_are_not_fallbacks (cs : List Combination) :
    ∀ c ∈ dropFallbacks cs, ∀ d ∈ cs, fallbackOf c d = false := by
  intro c hc d hd
  simp [dropFallbacks, List.mem_filter] at hc
  exact hc.2 d hd

/-- As many NR-only, or E-UTRA-NR, combinations as fit, from the first. -/
@[req "REQ-38331-5.6.1.4-010" "REQ-38331-5.6.1.4-020"]
def mainList (capacity : Nat) (nrOnly : Bool) (candidates : List Combination) :
    List Combination :=
  (candidates.filter (·.nrOnly == nrOnly)).take capacity

/-- The same for combinations with uplink Tx switching, when asked. -/
@[req "REQ-38331-5.6.1.4-015" "REQ-38331-5.6.1.4-024"]
def txSwitchList (requested : Bool) (capacity : Nat) (nrOnly : Bool)
    (candidates : List Combination) : List Combination :=
  if requested then mainList capacity nrOnly (candidates.filter (·.ulTxSwitch)) else []

/-- The SRS switching lists of each band combination. -/
structure SrsFields where
  timesNr : Bool := false
  affectedNr : Bool := false
  timesEutra : Bool := false
  requested : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-38331-5.6.1.4-011" "REQ-38331-5.6.1.4-012" "REQ-38331-5.6.1.4-016"
  "REQ-38331-5.6.1.4-017"]
def nrSrsFields (requested supported : Bool) : SrsFields :=
  { timesNr := requested && supported, affectedNr := requested && supported, requested }

@[req "REQ-38331-5.6.1.4-021" "REQ-38331-5.6.1.4-022" "REQ-38331-5.6.1.4-025"
  "REQ-38331-5.6.1.4-026"]
def mrdcSrsFields (requested supported : Bool) : SrsFields :=
  { nrSrsFields requested supported with timesEutra := requested && supported }

@[req "REQ-38331-5.6.1.4-013" "REQ-38331-5.6.1.4-018" "REQ-38331-5.6.1.4-023"
  "REQ-38331-5.6.1.4-027"]
def referenced (cs : List Combination) : List Nat := (cs.map (·.featureSetCombination)).eraseDups

/-- `a` can do all that `b` can. -/
def covers (a b : FsRow) : Bool :=
  a.capability.length == b.capability.length
    && (a.capability.zip b.capability).all fun p => p.2 ≤ p.1

/-- The rows referred to by the candidates, without those of the same or lower
capabilities as a kept one. -/
@[req "REQ-38331-5.6.1.4-014" "REQ-38331-5.6.1.4-028"]
def candidateRows (rows : List (Nat × FsRow)) (candidates : List Combination) : List FsRow :=
  ((rows.filter fun r => (referenced candidates).contains r.1).map (·.2)).foldl
    (fun kept r =>
      if kept.any (covers · r) then kept else kept.filter (!covers r ·) ++ [r]) []

/-- The feature sets of those rows; the UE may leave out the ones above the
requested maxima. -/
@[req "REQ-38331-5.6.1.4-007" "REQ-38331-5.6.1.4-008"]
def includedFeatureSets (u : Ue) (candidates : List Combination) : List Nat :=
  let all := ((candidateRows u.rows candidates).flatMap (·.featureSets)).eraseDups
  if u.leavesOutExceeding then all.filter (!u.exceeding.contains ·) else all

@[req "REQ-38331-5.6.1.4-019"]
def sidelinkRequested (rat : Rat) (e : Enquiry) : Bool := rat == .nr && e.sidelinkRequest

structure ReportedFilters where
  appliedFreqBandList : Option (List Nat)
  receivedFilters : Option Nat
  deriving Repr, DecidableEq

/-- The band list in force, absent for `nr` under `eutra-nr-only`, and the
enquiry extension. -/
@[req "REQ-38331-5.6.1.4-029" "REQ-38331-5.6.1.4-030" "REQ-38331-5.6.1.4-031"]
def reportedFilters (rat : Rat) (u : Ue) (e : Enquiry) : ReportedFilters :=
  { appliedFreqBandList := if rat == .nr && e.eutraNrOnly then none else some (bandList u e),
    receivedFilters := e.enquiryExt }

structure Container where
  bands : List Combination := []
  txSwitchBands : List Combination := []
  srs : SrsFields := {}
  featureSetCombinations : List Nat := []
  featureSets : List Nat := []
  sidelinkRequested : Bool := false
  filters : ReportedFilters
  deriving Repr

/-- The candidate list of one invocation. -/
def candidatesFor (rat : Rat) (u : Ue) (e : Enquiry) : List Combination :=
  dropFallbacks (removeNrOnly rat e.eutraNrOnly
    (compileCandidates (bandList u e) e.limits u.supported))

/-- The clause, for one requested RAT type. -/
def compileContainer (rat : Rat) (u : Ue) (e : Enquiry) : Container :=
  let c := candidatesFor rat u e
  let filters := reportedFilters rat u e
  match rat with
  | .eutra => { featureSets := includedFeatureSets u c, filters }
  | _ =>
    let nr := rat == .nr
    let main := mainList u.capacity nr c
    let switching := txSwitchList e.uplinkTxSwitchRequest u.capacity nr c
    { bands := main, txSwitchBands := switching,
      srs := if nr then nrSrsFields e.srsSwitchingTimeRequest u.srsCarrierSwitching
        else mrdcSrsFields e.srsSwitchingTimeRequest u.srsCarrierSwitching,
      featureSetCombinations := referenced (main ++ switching),
      featureSets := if nr then includedFeatureSets u c else [],
      sidelinkRequested := sidelinkRequested rat e, filters }

/-- No band combination refers to a feature set combination that the container
leaves out. -/
@[req "REQ-38331-5.6.1.4-001"]
theorem no_undefined_feature_set_combination (rat : Rat) (u : Ue) (e : Enquiry) :
    ∀ c ∈ (compileContainer rat u e).bands ++ (compileContainer rat u e).txSwitchBands,
      c.featureSetCombination ∈ (compileContainer rat u e).featureSetCombinations := by
  intro c hc
  cases rat
  case eutra => simp [compileContainer] at hc
  all_goals
    simp only [compileContainer] at hc ⊢
    rw [referenced, List.mem_eraseDups]
    exact List.mem_map.2 ⟨c, List.mem_append.2 (List.mem_append.1 hc), rfl⟩

#guard (compileContainer .nr { supported := [{ carriers := [{ band := 1 }] },
    { carriers := [{ band := 1 }, { band := 78 }] }] } { bandList := [78, 1] }).bands.length = 1
#guard releasedFrom [{ band := 1, uplink := false }] [{ band := 1 }, { band := 3 }]

end FiveGLean.TS38331.CapabilityBands
