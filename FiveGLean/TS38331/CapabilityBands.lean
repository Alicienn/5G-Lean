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

/-- A row of a feature set combination: the NR and E-UTRA feature sets it
refers to and what it can do. -/
structure FsRow where
  featureSets : List Nat
  eutraFeatureSets : List Nat := []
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
  /-- NR and E-UTRA feature sets above the requested maxima, and whether the UE
  leaves them out. -/
  exceeding : List Nat := []
  exceedingEutra : List Nat := []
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

/-- `supportedBandCombinationList`: for `nr` as many NR-only candidates as fit,
for `eutra-nr` as many E-UTRA-NR ones, from the first. -/
@[req "REQ-38331-5.6.1.4-010" "REQ-38331-5.6.1.4-020"]
def mainList (rat : Rat) (capacity : Nat) (candidates : List Combination) : List Combination :=
  match rat with
  | .nr => (candidates.filter (·.nrOnly)).take capacity
  | .eutraNr => (candidates.filter (!·.nrOnly)).take capacity
  | .eutra => []

/-- `supportedBandCombinationList-UplinkTxSwitch`, when asked: the same with the
combinations that support uplink Tx switching. -/
@[req "REQ-38331-5.6.1.4-015" "REQ-38331-5.6.1.4-024"]
def txSwitchList (rat : Rat) (e : Enquiry) (capacity : Nat) (candidates : List Combination) :
    List Combination :=
  if e.uplinkTxSwitchRequest then mainList rat capacity (candidates.filter (·.ulTxSwitch)) else []

/-- The SRS switching lists of each band combination. -/
structure SrsFields where
  timesNr : Bool := false
  affectedNr : Bool := false
  timesEutra : Bool := false
  /-- `srs-SwitchingTimeRequested`. -/
  requested : Bool := false
  deriving Repr, DecidableEq

/-- With `srs-SwitchingTimeRequest`: the NR lists, and for `eutra-nr` the E-UTRA
one, from a UE that supports SRS carrier switching; `requested` in any case. -/
@[req "REQ-38331-5.6.1.4-011" "REQ-38331-5.6.1.4-012" "REQ-38331-5.6.1.4-021"
  "REQ-38331-5.6.1.4-022"]
def srsFields (rat : Rat) (u : Ue) (e : Enquiry) : SrsFields :=
  if rat != .eutra && e.srsSwitchingTimeRequest then
    { timesNr := u.srsCarrierSwitching, affectedNr := u.srsCarrierSwitching,
      timesEutra := rat == .eutraNr && u.srsCarrierSwitching, requested := true }
  else {}

/-- The same for the uplink Tx switching list, when it is asked for. -/
@[req "REQ-38331-5.6.1.4-016" "REQ-38331-5.6.1.4-017" "REQ-38331-5.6.1.4-025"
  "REQ-38331-5.6.1.4-026"]
def txSwitchSrsFields (rat : Rat) (u : Ue) (e : Enquiry) : SrsFields :=
  if e.uplinkTxSwitchRequest then srsFields rat u e else {}

/-- The identities of the feature set combinations referred to. -/
def referenced (cs : List Combination) : List Nat := (cs.map (·.featureSetCombination)).eraseDups

/-- `a` can do all that `b` can. -/
def covers (a b : FsRow) : Bool :=
  a.capability.length == b.capability.length
    && (a.capability.zip b.capability).all fun p => p.2 ≤ p.1

/-- Without the rows of the same or lower capabilities as a kept one. -/
def prune (rows : List FsRow) : List FsRow :=
  rows.foldl (fun kept r =>
    if kept.any (covers · r) then kept else kept.filter (!covers r ·) ++ [r]) []

/-- The row refers to a feature set that the UE leaves out. -/
def excluded (u : Ue) (r : FsRow) : Bool :=
  u.leavesOutExceeding &&
    (r.featureSets.any u.exceeding.contains || r.eutraFeatureSets.any u.exceedingEutra.contains)

/-- The candidate feature set combinations: those the candidates refer to, each
without its rows of the same or lower capabilities. -/
@[req "REQ-38331-6.3.3-025"]
def candidateCombinations (u : Ue) (candidates : List Combination) : List (Nat × List FsRow) :=
  (referenced candidates).map fun i =>
    (i, prune (((u.rows.filter (·.1 == i)).map (·.2)).filter (!excluded u ·)))

/-- `featureSetCombinations`: those that the listed band combinations refer
to. -/
@[req "REQ-38331-5.6.1.4-013" "REQ-38331-5.6.1.4-018" "REQ-38331-5.6.1.4-023"
  "REQ-38331-5.6.1.4-027"]
def featureSetCombinationsFor (u : Ue) (candidates listed switching : List Combination) :
    List (Nat × List FsRow) :=
  (candidateCombinations u candidates).filter fun x =>
    (referenced (listed ++ switching)).contains x.1

/-- `featureSets` of the `nr` container: the NR feature sets of the candidate
feature set combinations; those above the requested maxima may be left out. -/
@[req "REQ-38331-5.6.1.4-007" "REQ-38331-5.6.1.4-014"]
def featureSets (rat : Rat) (u : Ue) (candidates : List Combination) : List Nat :=
  if rat == .nr then
    (((candidateCombinations u candidates).flatMap (·.2)).flatMap (·.featureSets)).eraseDups
  else []

/-- `featureSetsEUTRA` of the `eutra` container. -/
@[req "REQ-38331-5.6.1.4-008" "REQ-38331-5.6.1.4-028"]
def featureSetsEutra (rat : Rat) (u : Ue) (candidates : List Combination) : List Nat :=
  if rat == .eutra then
    (((candidateCombinations u candidates).flatMap (·.2)).flatMap (·.eutraFeatureSets)).eraseDups
  else []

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
  txSwitchSrs : SrsFields := {}
  featureSetCombinations : List (Nat × List FsRow) := []
  featureSets : List Nat := []
  featureSetsEutra : List Nat := []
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
  let listed := mainList rat u.capacity c
  let switching := txSwitchList rat e u.capacity c
  { bands := listed, txSwitchBands := switching,
    srs := srsFields rat u e, txSwitchSrs := txSwitchSrsFields rat u e,
    featureSetCombinations := featureSetCombinationsFor u c listed switching,
    featureSets := featureSets rat u c, featureSetsEutra := featureSetsEutra rat u c,
    sidelinkRequested := sidelinkRequested rat e, filters := reportedFilters rat u e }

private theorem mem_listed (rat : Rat) (u : Ue) (e : Enquiry) (c : Combination)
    (h : c ∈ (compileContainer rat u e).bands ++ (compileContainer rat u e).txSwitchBands) :
    c ∈ candidatesFor rat u e ∧ rat ≠ .eutra ∧ (rat = .eutraNr → c.nrOnly = false) := by
  have main : ∀ l : List Combination, c ∈ mainList rat u.capacity l →
      c ∈ l ∧ rat ≠ .eutra ∧ (rat = .eutraNr → c.nrOnly = false) := by
    intro l hl
    cases rat
    · have := List.mem_filter.mp (List.mem_of_mem_take hl)
      exact ⟨this.1, by simp, by simp⟩
    · have := List.mem_filter.mp (List.mem_of_mem_take hl)
      exact ⟨this.1, by simp, fun _ => by simpa using this.2⟩
    · simp [mainList] at hl
  rcases List.mem_append.mp h with h | h
  · exact main _ h
  · simp only [compileContainer, txSwitchList] at h
    split at h
    · obtain ⟨hm, hr⟩ := main _ h
      exact ⟨(List.mem_filter.mp hm).1, hr⟩
    · simp at h

/-- An E-UTRA-NR candidate of the `nr` or `eutra-nr` request is a candidate of
the `eutra` request with the same filters. -/
private theorem mixed_candidate_of_eutra (rat : Rat) (u : Ue) (e : Enquiry) (c : Combination)
    (h : c ∈ candidatesFor rat u e) (hm : c.nrOnly = false) : c ∈ candidatesFor .eutra u e := by
  unfold candidatesFor dropFallbacks at h ⊢
  obtain ⟨hc, hf⟩ := List.mem_filter.mp h
  have mono : ∀ d ∈ removeNrOnly .eutra e.eutraNrOnly
      (compileCandidates (bandList u e) e.limits u.supported),
      d ∈ removeNrOnly rat e.eutraNrOnly
        (compileCandidates (bandList u e) e.limits u.supported) := by
    intro d hd
    simp only [removeNrOnly, beq_self_eq_true, Bool.or_true, ite_true] at hd
    obtain ⟨hd, hn⟩ := List.mem_filter.mp hd
    unfold removeNrOnly
    split
    · exact List.mem_filter.mpr ⟨hd, hn⟩
    · exact hd
  refine List.mem_filter.mpr ⟨?_, ?_⟩
  · have : c ∈ compileCandidates (bandList u e) e.limits u.supported := by
      unfold removeNrOnly at hc
      split at hc
      · exact (List.mem_filter.mp hc).1
      · exact hc
    simp only [removeNrOnly, beq_self_eq_true, Bool.or_true, ite_true]
    exact List.mem_filter.mpr ⟨this, by simp [hm]⟩
  · simp only [Bool.not_eq_true', List.any_eq_false] at hf ⊢
    exact fun d hd => hf d (mono d hd)

/-- The containers of one enquiry are consistent: every listed band combination
refers to an included feature set combination, the NR feature sets of those
combinations are in the `nr` container, and the E-UTRA ones of the `eutra-nr`
container are in the `eutra` container. -/
@[req "REQ-38331-5.6.1.4-001"]
theorem containers_consistent (u : Ue) (e : Enquiry) :
    (∀ rat, ∀ c ∈ (compileContainer rat u e).bands ++ (compileContainer rat u e).txSwitchBands,
      c.featureSetCombination ∈ (compileContainer rat u e).featureSetCombinations.map (·.1)) ∧
    (∀ rat, ∀ x ∈ (compileContainer rat u e).featureSetCombinations, ∀ r ∈ x.2,
      ∀ f ∈ r.featureSets, f ∈ (compileContainer .nr u e).featureSets) ∧
    (∀ x ∈ (compileContainer .eutraNr u e).featureSetCombinations, ∀ r ∈ x.2,
      ∀ f ∈ r.eutraFeatureSets, f ∈ (compileContainer .eutra u e).featureSetsEutra) := by
  have same : candidatesFor .eutraNr u e = candidatesFor .nr u e := by
    simp [candidatesFor, removeNrOnly]
  refine ⟨fun rat c hc => ?_, fun rat x hx r hr f hf => ?_, fun x hx r hr f hf => ?_⟩
  · have hm := (mem_listed rat u e c hc).1
    have hr : c.featureSetCombination ∈ referenced (candidatesFor rat u e) := by
      rw [referenced, List.mem_eraseDups]
      exact List.mem_map.2 ⟨c, hm, rfl⟩
    refine List.mem_map.2 ⟨_, List.mem_filter.2 ⟨List.mem_map.2 ⟨_, hr, rfl⟩, ?_⟩, rfl⟩
    rw [List.contains_iff_mem, referenced, List.mem_eraseDups]
    exact List.mem_map.2 ⟨c, hc, rfl⟩
  · obtain ⟨hx, hl⟩ := List.mem_filter.mp hx
    have nr : x ∈ candidateCombinations u (candidatesFor .nr u e) := by
      cases rat
      · exact hx
      · rwa [same] at hx
      · rw [List.contains_iff_mem, referenced, List.mem_eraseDups] at hl
        simp [mainList, txSwitchList] at hl
    simp only [compileContainer, featureSets, beq_self_eq_true, ite_true, List.mem_eraseDups,
      List.mem_flatMap]
    exact ⟨r, ⟨x, nr, hr⟩, hf⟩
  · obtain ⟨hx, hl⟩ := List.mem_filter.mp hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    rw [List.contains_iff_mem, referenced, List.mem_eraseDups, List.mem_map] at hl
    obtain ⟨c, hc, hi⟩ := hl
    obtain ⟨hcand, _, hmixed⟩ := mem_listed .eutraNr u e c hc
    have heutra := mixed_candidate_of_eutra .eutraNr u e c hcand (hmixed rfl)
    have hr' : i ∈ referenced (candidatesFor .eutra u e) := by
      rw [referenced, List.mem_eraseDups]
      exact List.mem_map.2 ⟨c, heutra, hi⟩
    simp only [compileContainer, featureSetsEutra, beq_self_eq_true, ite_true,
      List.mem_eraseDups, List.mem_flatMap]
    exact ⟨r, ⟨_, List.mem_map.2 ⟨i, hr', rfl⟩, hr⟩, hf⟩

#guard (compileContainer .nr { supported := [{ carriers := [{ band := 1 }] },
    { carriers := [{ band := 1 }, { band := 78 }] }] } { bandList := [78, 1] }).bands.length = 1
#guard releasedFrom [{ band := 1, uplink := false }] [{ band := 1 }, { band := 3 }]

end FiveGLean.TS38331.CapabilityBands
