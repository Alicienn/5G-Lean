/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38331.FieldMessages

/-!
# TS 38.331 clauses 6.3.3 and 6.3.4: capability and other information elements

How the UE fills its capability lists, what the request filter lets it
report, and the field descriptions of the application layer, area and
logging elements.
-/

namespace FiveGLean.TS38331.FieldCaps

open FiveGLean.Spec

/-! ## Band combination lists -/

/-- The later releases of a band combination list, and of its band pair
lists, are parallel to the list they extend. -/
@[req "REQ-38331-6.3.3-001" "REQ-38331-6.3.3-002" "REQ-38331-6.3.3-003"
  "REQ-38331-6.3.3-004"]
def combinationExtensionsValid {α β : Type} (base : List α)
    (extensions : List (Option (List β))) : Bool :=
  extensions.all (FieldMsg.parallelList base)

@[req "REQ-38331-6.3.3-006" "REQ-38331-6.3.3-008" "REQ-38331-6.3.3-010"
  "REQ-38331-6.3.3-032"]
def bandPairExtensionValid {α β : Type} := @FieldMsg.parallelList α β

/-- Releases of the switching pair list a UE reports. -/
@[req "REQ-38331-6.3.3-005" "REQ-38331-6.3.3-007"]
def switchingListReleases (twoTxBoth threeTxTwoBands : Bool) : List Nat :=
  if threeTxTwoBands then [16, 19] else if twoTxBoth then [16, 17] else [16]

/-- All unordered pairs of the uplink bands. -/
@[req "REQ-38331-6.3.3-009"]
def bandPairs {α : Type} : List α → List (α × α)
  | [] => []
  | b :: bs => bs.map (b, ·) ++ bandPairs bs

/-- Any two bands, in their order in the combination, form a listed pair. -/
theorem every_pair_listed {α : Type} (l : List α) (a b : α) (h : [a, b].Sublist l) :
    (a, b) ∈ bandPairs l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rw [bandPairs, List.mem_append]
    cases h with
    | cons _ h' => exact Or.inr (ih h')
    | cons_cons _ h' =>
      exact Or.inl (List.mem_map.mpr ⟨b, List.singleton_sublist.mp h', rfl⟩)

#guard bandPairs [1, 2, 3, 4] = [(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

inductive Switching where
  | oneTxOneTx
  | oneTxTwoTx
  | twoTxTwoTx
  deriving Repr, DecidableEq

/-- Which switching periods (1T, 2T) are reported for a band pair. -/
@[req "REQ-38331-6.3.3-011" "REQ-38331-6.3.3-012" "REQ-38331-6.3.3-013"]
def switchingPeriods : Switching → Bool × Bool
  | .oneTxOneTx => (true, false)
  | .oneTxTwoTx => (true, false)
  | .twoTxTwoTx => (true, true)

theorem one_tx_period_always (s : Switching) : (switchingPeriods s).1 = true := by
  cases s <;> rfl

/-- The list for the `k`-th band (from 0) of an intra-band component has
`k` entries less than the band list. -/
@[req "REQ-38331-6.3.3-014" "REQ-38331-6.3.3-015" "REQ-38331-6.3.3-016"
  "REQ-38331-6.3.3-017"]
def entriesForBand (bands k : Nat) : Nat := bands - k

@[req "REQ-38331-6.3.3-018" "REQ-38331-6.3.3-019"]
def entriesForEutraBand := entriesForBand

theorem second_band_one_less (n : Nat) (h : 0 < n) : entriesForBand n 1 + 1 = n := by
  unfold entriesForBand
  omega

/-- The entries follow the order of the NR bands of the inter-band
combination. -/
@[req "REQ-38331-6.3.3-020"]
def orderedAsBands {α : Type} (bandOrder : List Nat) (entry : Nat → α) : List α :=
  bandOrder.map entry

/-! ## Feature sets and codebooks -/

/-- A codebook type is given per band, and per band combination unless there
is a single carrier. -/
@[req "REQ-38331-6.3.3-021" "REQ-38331-6.3.3-022" "REQ-38331-6.3.3-023"]
def CodebookReported (supported singleCc perBand perCombination : Bool) : Prop :=
  supported = true → perBand = true ∧ (singleCc = false → perCombination = true)

instance (a b c d : Bool) : Decidable (CodebookReported a b c d) := by
  unfold CodebookReported; infer_instance

/-- The feature sets of one position across the bands of a combination. -/
@[req "REQ-38331-6.3.3-024"]
def atPosition {α : Type} (perBand : List (List α)) (i : Nat) : List α :=
  perBand.filterMap (·[i]?)

/-- Drop the entries that another entry covers. -/
@[req "REQ-38331-6.3.3-025"]
def prune {α : Type} (covers : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs =>
    let rest := prune covers xs
    if rest.any (covers · x) then rest else x :: rest.filter (fun y => !covers x y)

/-- Pruning loses no capability: every entry is covered by a kept one. -/
theorem prune_covers {α : Type} (covers : α → α → Bool) (refl : ∀ a, covers a a = true)
    (trans : ∀ a b c, covers a b = true → covers b c = true → covers a c = true)
    (l : List α) : ∀ x ∈ l, ∃ y ∈ prune covers l, covers y x = true := by
  induction l with
  | nil => simp
  | cons a as ih =>
    intro x hx
    simp only [prune]
    split
    · rename_i h
      rcases List.mem_cons.mp hx with rfl | hx
      · simpa using h
      · exact ih x hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨x, List.mem_cons_self, refl x⟩
      · obtain ⟨y, hy, hyx⟩ := ih x hx
        by_cases hay : covers a y = true
        · exact ⟨a, List.mem_cons_self, trans _ _ _ hay hyx⟩
        · exact ⟨y, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hy, by simpa using hay⟩), hyx⟩

theorem prune_subset {α : Type} (covers : α → α → Bool) (l : List α) :
    ∀ x ∈ prune covers l, x ∈ l := by
  induction l with
  | nil => simp [prune]
  | cons a as ih =>
    intro x hx
    simp only [prune] at hx
    split at hx
    · exact List.mem_cons_of_mem _ (ih x hx)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih x (List.mem_filter.mp hx).1)

/-- At least one per-carrier feature set for each supported carrier, unless
fewer are listed to add functionality. -/
@[req "REQ-38331-6.3.3-026" "REQ-38331-6.3.3-028"]
def enoughPerCc (ids carriers : Nat) (additional : Bool) : Bool := additional || carriers ≤ ids

/-- Each configured carrier follows one of the listed feature sets. -/
@[req "REQ-38331-6.3.3-027" "REQ-38331-6.3.3-029"]
def carriersAllowed (ids configured : List Nat) : Bool := configured.all ids.contains

theorem per_cc_order_irrelevant {ids ids' : List Nat} (h : ids.Perm ids') (c : List Nat) :
    carriersAllowed ids c = carriersAllowed ids' c := by
  unfold carriersAllowed
  congr 1
  funext x
  rw [Bool.eq_iff_iff]
  simpa using h.mem_iff

/-- The per band value is further limited when both frequency ranges are
configured. -/
@[req "REQ-38331-6.3.3-030"]
def mimoLimit (bothRanges : Bool) (perBand perRange : Nat) : Nat :=
  if bothRanges then min perBand perRange else perBand

theorem mimo_limit_le (b : Bool) (p r : Nat) : mimoLimit b p r ≤ p := by
  unfold mimoLimit
  split <;> omega

/-- Fields of the FR differentiation are only set inside it. -/
@[req "REQ-38331-6.3.3-031"]
def frxDiffOnlyInside (insideDiff fieldSet : Bool) : Bool := insideDiff || !fieldSet

/-- The E-UTRA sidelink parameters carried, without the support combinations
that are left out. -/
@[req "REQ-38331-6.3.3-033"]
def sidelinkContainer (v1430 v1530 v1540 : List String) : List String :=
  (v1430.filter fun f => f != "v2x-eNB-Scheduled-r14" && f != "V2X-SupportedBandCombination-r14")
    ++ (v1530.filter (· != "V2X-SupportedBandCombination-r1530")) ++ v1540

/-! ## The capability request filter -/

structure Filter where
  fallbackGroup5 : Bool := false
  neDc : Bool := false
  nrDc : Bool := false
  lowerMsd : Bool := false
  omitEnDc : Bool := false
  ulTxSwitch : Bool := false
  powerClass : Option Nat := none
  deriving Repr, DecidableEq

structure Combination where
  fr2Group : Option Nat := none
  neDc : Bool := false
  enDc : Bool := false
  nrDc : Bool := false
  deriving Repr, DecidableEq

/-- With the group 5 filter, a group 2 or 3 combination is left out when a
group 5 one of at least the same capabilities is reported. -/
@[req "REQ-38331-6.3.3-034"]
def fallbackFiltered (f : Filter) (covered : Bool) (c : Combination) : Bool :=
  f.fallbackGroup5 && covered && (c.fr2Group == some 2 || c.fr2Group == some 3)

/-- The kinds of support a UE may indicate under a filter. -/
@[req "REQ-38331-6.3.3-035" "REQ-38331-6.3.3-037" "REQ-38331-6.3.3-038"
  "REQ-38331-6.3.3-045"]
def mayIndicate (f : Filter) : String → Bool
  | "NE-DC" => f.neDc
  | "NR-DC" => f.nrDc
  | "lower MSD" => f.lowerMsd
  | "UL Tx switching" => f.ulTxSwitch
  | _ => true

/-- The list a band combination is put in. -/
@[req "REQ-38331-6.3.3-036"]
def listOf (c : Combination) : String :=
  if c.neDc && !c.enDc then "supportedBandCombinationListNEDC-Only"
  else "supportedBandCombinationList"

theorem both_go_to_main_list (c : Combination) (h : c.enDc = true) :
    listOf c = "supportedBandCombinationList" := by
  simp [listOf, h]

/-- The power class of a lower MSD report. -/
@[req "REQ-38331-6.3.3-039"]
def msdPowerClass (requested : Option Nat) (highestSupported : Nat) : Nat :=
  requested.getD highestSupported

@[req "REQ-38331-6.3.3-040"]
def omitted (f : Filter) (onlyEnDc : Bool) : Bool := f.omitEnDc && onlyEnDc

/-- A cell grouping puts the listed bands in the MCG; it splits a pair if only
one of the two is there. -/
@[req "REQ-38331-6.3.3-042" "REQ-38331-6.3.3-043"]
def splits (mcg : List Nat) (a b : Nat) : Bool := mcg.contains a != mcg.contains b

/-- The groupings indicated are those that keep together the bands the UE only
supports in one cell group; where no such limit exists, the network is free
to aggregate them. -/
@[req "REQ-38331-6.3.3-041" "REQ-38331-6.3.3-044"]
def indicatedGroupings (sameGroup : List (Nat × Nat)) (groupings : List (List Nat)) :
    List (List Nat) :=
  groupings.filter fun g => sameGroup.all fun p => !splits g p.1 p.2

theorem indicated_keeps_together (s : List (Nat × Nat)) (gs : List (List Nat)) :
    ∀ g ∈ indicatedGroupings s gs, ∀ p ∈ s, splits g p.1 p.2 = false := by
  intro g hg p hp
  have := (List.mem_filter.mp hg).2
  simpa using (List.all_eq_true.mp this) p hp

#guard indicatedGroupings [(41, 78)] [[1], [1, 41]] = [[1]]

/-! ## Application layer measurements (6.3.4) -/

@[req "REQ-38331-6.3.4-001"]
def mayStartSession (area : Option (List Nat)) (cell : Nat) : Bool :=
  area.all (·.contains cell)

structure AppMeas where
  ranVisible : Bool := false
  segmentation : Bool := false
  sessionStatus : Option Bool := none
  playoutDelay : Bool := false
  deriving Repr, DecidableEq

/-- A field needing segmented reports is only configured with that
capability. -/
@[req "REQ-38331-6.3.4-003" "REQ-38331-6.3.4-004"]
def segmentationValid (ueSegments : Bool) (c : AppMeas) : Bool := !c.segmentation || ueSegments

/-- What the UE reports for a session event under a configuration. -/
@[req "REQ-38331-6.3.4-002" "REQ-38331-6.3.4-005" "REQ-38331-6.3.4-006"
  "REQ-38331-6.3.4-007"]
def reported (c : AppMeas) (startOrStop : Bool) : List String :=
  (if c.ranVisible then ["RAN visible report"] else [])
    ++ (if c.sessionStatus == some true && startOrStop then ["session status"] else [])
    ++ (if c.playoutDelay then ["playout delay"] else [])

theorem no_status_when_false (c : AppMeas) (e : Bool) (h : c.sessionStatus = some false) :
    "session status" ∉ reported c e := by
  unfold reported
  rw [h]
  cases c.ranVisible <;> cases c.playoutDelay <;> simp

/-! ## Area, neighbour and other configuration (6.3.4) -/

/-- A PLMN may appear in several entries, which all count. -/
@[req "REQ-38331-6.3.4-008"]
def cagsOf (list : List (Nat × List Nat)) (plmn : Nat) : List Nat :=
  (list.filter (·.1 == plmn)).flatMap (·.2)

#guard cagsOf [(1, [5]), (2, [6]), (1, [7])] 1 = [5, 7]

/-- Ranges of physical cell identities may overlap. -/
@[req "REQ-38331-6.3.4-009"]
def inRanges (ranges : List (Nat × Nat)) (pci : Nat) : Bool :=
  ranges.any fun r => r.1 ≤ pci && pci < r.1 + r.2

@[req "REQ-38331-6.3.4-010"]
def assumedCrsPorts (atLeastTwo : Bool) : Nat := if atLeastTwo then 2 else 1

@[req "REQ-38331-6.3.4-011"]
def closestLocations (n : Nat) (byDistance : List Nat) : List Nat := byDistance.take n

/-- UL traffic information is reported for the listed flows of the listed
sessions. -/
@[req "REQ-38331-6.3.4-012" "REQ-38331-6.3.4-013"]
def trafficReported (sessions : List (Nat × List Nat)) (session qfi : Nat) : Bool :=
  sessions.any fun s => s.1 == session && s.2.contains qfi

@[req "REQ-38331-6.3.4-014"]
def shrForDaps (configured handoverOk sourceRlf : Bool) : Bool :=
  configured && handoverOk && sourceRlf

/-- Durations of the visited cell list saturate at 4095 s. -/
@[req "REQ-38331-6.3.4-015" "REQ-38331-6.3.4-016"]
def cappedDuration (seconds : Nat) : Nat := min seconds 4095

theorem duration_fits (s : Nat) : cappedDuration s < 4096 := by
  unfold cappedDuration
  omega

end FiveGLean.TS38331.FieldCaps
