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

/-- The later releases of `BandCombinationList` have one entry per entry of the
list without suffix, in the same order. -/
@[req "REQ-38331-6.3.3-001"]
def bandCombinationListReleases {α β : Type} (bandCombinationList : List α)
    (laterReleases : List (Option (List β))) : Option (List (List (α × Option β))) :=
  laterReleases.mapM (ListRules.paired bandCombinationList)

/-- `supportedBandCombinationListNEDC-Only-v1610` follows the entries of the
`BandCombinationList` of `supportedBandCombinationListNEDC-Only`. -/
@[req "REQ-38331-6.3.3-002"]
def nedcOnlyListV1610 {α β : Type} (supportedBandCombinationListNedcOnly : List α)
    (supportedBandCombinationListNedcOnlyV1610 : Option (List β)) :
    Option (List (α × Option β)) :=
  ListRules.paired supportedBandCombinationListNedcOnly supportedBandCombinationListNedcOnlyV1610

/-- The same for `supportedBandCombinationListNEDC-Only-v15a0`. -/
@[req "REQ-38331-6.3.3-003"]
def nedcOnlyListV15a0 {α β : Type} (supportedBandCombinationListNedcOnly : List α)
    (supportedBandCombinationListNedcOnlyV15a0 : Option (List β)) :
    Option (List (α × Option β)) :=
  ListRules.paired supportedBandCombinationListNedcOnly supportedBandCombinationListNedcOnlyV15a0

/-- The later releases of `BandCombinationList-UplinkTxSwitch` have one entry per
entry of `BandCombinationList-UplinkTxSwitch-r16`, in the same order. -/
@[req "REQ-38331-6.3.3-004"]
def uplinkTxSwitchListReleases {α β : Type} (bandCombinationListUplinkTxSwitchR16 : List α)
    (laterReleases : List (Option (List β))) : Option (List (List (α × Option β))) :=
  laterReleases.mapM (ListRules.paired bandCombinationListUplinkTxSwitchR16)

/-- `supportedBandPairListNR-v1700` and `-v1900` follow the entries of
`supportedBandPairListNR-r16`, in the same order. -/
@[req "REQ-38331-6.3.3-006" "REQ-38331-6.3.3-008"]
def pairListsR16 {α β γ : Type} (r16 : List α) (v1700 : Option (List β))
    (v1900 : Option (List γ)) : Option (List (α × Option β) × List (α × Option γ)) :=
  (ListRules.paired r16 v1700).bind fun a => (ListRules.paired r16 v1900).map (a, ·)

/-- `supportedBandPairListNR-v1840` follows the entries of
`supportedBandPairListNR-r18`, in the same order. -/
@[req "REQ-38331-6.3.3-010"]
def pairListR18 {α β : Type} (r18 : List α) (v1840 : Option (List β)) :
    Option (List (α × Option β)) :=
  ListRules.paired r18 v1840

/-- `supportedBandListNR-v16c0` follows the entries of `supportedBandListNR`, in
the same order. -/
@[req "REQ-38331-6.3.3-032"]
def bandList {α β : Type} (supportedBandListNR : List α) (v16c0 : Option (List β)) :
    Option (List (α × Option β)) :=
  ListRules.paired supportedBandListNR v16c0

/-- A UE that supports 2Tx-2Tx switching includes both
`supportedBandPairListNR-r16` and `-v1700`. -/
@[req "REQ-38331-6.3.3-005"]
def pairListsFor2Tx2Tx (supports2Tx2TxSwitching includesSupportedBandPairListNrR16
    includesSupportedBandPairListNrV1700 : Bool) : Bool :=
  !supports2Tx2TxSwitching
    || includesSupportedBandPairListNrR16 && includesSupportedBandPairListNrV1700

/-- A 3Tx UE that switches between two uplink bands with up to 2Tx per band
indicates both `supportedBandPairListNR-r16` and `-v1900`. -/
@[req "REQ-38331-6.3.3-007"]
def pairListsFor3TxTwoBands (supports3TxSwitchingTwoBandsUpTo2TxPerBand
    includesSupportedBandPairListNrR16 includesSupportedBandPairListNrV1900 : Bool) : Bool :=
  !supports3TxSwitchingTwoBandsUpTo2TxPerBand
    || includesSupportedBandPairListNrR16 && includesSupportedBandPairListNrV1900

/-- All unordered pairs of the uplink bands. -/
@[req "REQ-38331-6.3.3-009"]
def uplinkBandPairs {α : Type} : (uplinkBands : List α) → List (α × α)
  | [] => []
  | b :: bs => bs.map (b, ·) ++ uplinkBandPairs bs

/-- Any two bands, in their order in the combination, form a listed pair. -/
theorem every_pair_listed {α : Type} (l : List α) (a b : α) (h : [a, b].Sublist l) :
    (a, b) ∈ uplinkBandPairs l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rw [uplinkBandPairs, List.mem_append]
    cases h with
    | cons _ h' => exact Or.inr (ih h')
    | cons_cons _ h' =>
      exact Or.inl (List.mem_map.mpr ⟨b, List.singleton_sublist.mp h', rfl⟩)

#guard uplinkBandPairs [1, 2, 3, 4] = [(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

inductive Switching where
  | oneTxOneTx
  | oneTxTwoTx
  | twoTxTwoTx
  deriving Repr, DecidableEq

/-- The switching periods that `ULTxSwitchingBandPair-r18` includes. -/
structure UlTxSwitchingBandPairPeriods where
  switchingPeriodFor1T : Bool
  switchingPeriodFor2T : Bool
  deriving Repr, DecidableEq

/-- Which switching periods are included for a band pair, by the largest
switching case that it supports. -/
@[req "REQ-38331-6.3.3-011"]
def ulTxSwitchingBandPairPeriods : Switching → UlTxSwitchingBandPairPeriods
  | .oneTxOneTx => { switchingPeriodFor1T := true, switchingPeriodFor2T := false }
  | .oneTxTwoTx => { switchingPeriodFor1T := true, switchingPeriodFor2T := false }
  | .twoTxTwoTx => { switchingPeriodFor1T := true, switchingPeriodFor2T := true }

theorem one_tx_period_always (s : Switching) :
    (ulTxSwitchingBandPairPeriods s).switchingPeriodFor1T = true := by
  cases s <;> rfl

/-- The switching cases a band pair supports, given the largest of them. -/
def supportedSwitching : Switching → List Switching
  | .oneTxOneTx => [.oneTxOneTx]
  | .oneTxTwoTx => [.oneTxOneTx, .oneTxTwoTx]
  | .twoTxTwoTx => [.oneTxOneTx, .oneTxTwoTx, .twoTxTwoTx]

/-- A pair with 1Tx-2Tx switching also has 1Tx-1Tx switching and reports the
1T period. -/
@[req "REQ-38331-6.3.3-012"]
theorem one_tx_two_tx_pair :
    Switching.oneTxOneTx ∈ supportedSwitching .oneTxTwoTx ∧
      (ulTxSwitchingBandPairPeriods .oneTxTwoTx).switchingPeriodFor1T = true := by decide

/-- A pair with 2Tx-2Tx switching also has 1Tx-2Tx and 1Tx-1Tx switching and
reports both periods. -/
@[req "REQ-38331-6.3.3-013"]
theorem two_tx_two_tx_pair :
    Switching.oneTxTwoTx ∈ supportedSwitching .twoTxTwoTx ∧
      Switching.oneTxOneTx ∈ supportedSwitching .twoTxTwoTx ∧
      (ulTxSwitchingBandPairPeriods .twoTxTwoTx).switchingPeriodFor2T = true ∧
      (ulTxSwitchingBandPairPeriods .twoTxTwoTx).switchingPeriodFor1T = true := by decide

/-- The bands that the entries listed for the `k`-th band (from 0) of `bandList`
are about, in order: that band and each band after it. -/
def entriesFrom {α : Type} (bandList : List α) (k : Nat) : List α := bandList.drop k

/-- The entries listed for the `k`-th band (from 0) of `bandList`, each with the
band it is about: one for that band and one for each band after it, in order.
`none` when the number of entries is another one. -/
def switchingEntries {α β : Type} (bandList : List α) (k : Nat) (entries : List β) :
    Option (List (α × β)) :=
  if entries.length = (entriesFrom bandList k).length then
    some ((entriesFrom bandList k).zip entries)
  else none

/-- A `BandParameters` entry of the `bandList` of a band combination is for an
NR band or for an E-UTRA band. -/
inductive BandParameters where
  | nr (band : Nat)
  | eutra (band : Nat)
  deriving Repr, DecidableEq

/-- The NR bands of `bandList`, in its order. -/
def nrBands (bandList : List BandParameters) : List Nat :=
  bandList.filterMap fun
    | .nr band => some band
    | .eutra _ => none

/-- The E-UTRA bands of `bandList`, in its order. -/
def eutraBands (bandList : List BandParameters) : List Nat :=
  bandList.filterMap fun
    | .eutra band => some band
    | .nr _ => none

/-- For the first NR band there is one entry per NR band of `bandList`. This is
the rule of `srs-SwitchingSimultaneousList` and `srs-SwitchingTimesListNR`. -/
@[req "REQ-38331-6.3.3-014" "REQ-38331-6.3.3-016"]
def firstNrBandEntries {β : Type} (bandList : List BandParameters) (entries : List β) :
    Option (List (Nat × β)) :=
  switchingEntries (nrBands bandList) 0 entries

/-- For the second NR band there is one entry less, the first of them for the
second NR band. -/
@[req "REQ-38331-6.3.3-015" "REQ-38331-6.3.3-017"]
def secondNrBandEntries {β : Type} (bandList : List BandParameters) (entries : List β) :
    Option (List (Nat × β)) :=
  switchingEntries (nrBands bandList) 1 entries

/-- For the first E-UTRA band there is one entry per E-UTRA band of `bandList`
(`srs-SwitchingTimesListEUTRA`). -/
@[req "REQ-38331-6.3.3-018"]
def firstEutraBandEntries {β : Type} (bandList : List BandParameters) (entries : List β) :
    Option (List (Nat × β)) :=
  switchingEntries (eutraBands bandList) 0 entries

/-- For the second E-UTRA band there is one entry less, the first of them for
the second E-UTRA band. -/
@[req "REQ-38331-6.3.3-019"]
def secondEutraBandEntries {β : Type} (bandList : List BandParameters) (entries : List β) :
    Option (List (Nat × β)) :=
  switchingEntries (eutraBands bandList) 1 entries

/-- `supportedIntraENDC-BandCombinationList` has its entries in the order of the
NR band entries that `bandList` of the inter-band (NG)EN-DC combination has for
its intra-band components; `intraBand` tells those bands. -/
@[req "REQ-38331-6.3.3-020"]
def orderedAsBands {α : Type} (bandList : List BandParameters) (intraBand : Nat → Bool)
    (entry : Nat → α) : List α :=
  ((nrBands bandList).filter intraBand).map entry

/-! ## Feature sets and codebooks -/

/-- A codebook type is given per band, and per band combination unless there
is a single carrier. -/
def CodebookReported (supported singleCc perBand perCombination : Bool) : Prop :=
  supported = true → perBand = true ∧ (singleCc = false → perCombination = true)

instance (a b c d : Bool) : Decidable (CodebookReported a b c d) := by
  unfold CodebookReported; infer_instance

/-- For a supported codebook type, `supportedCSI-RS-ResourceListAlt` is in
`codebookParametersPerBand` and, unless there is a single carrier, in
`codebookParametersPerBC`. -/
@[req "REQ-38331-6.3.3-021"]
def supportedCsiRsResourceListAltReported (codebookTypeSupported singleCc
    inCodebookParametersPerBand inCodebookParametersPerBC : Bool) : Bool :=
  decide (CodebookReported codebookTypeSupported singleCc inCodebookParametersPerBand
    inCodebookParametersPerBC)

/-- The same for `supportedCSI-RS-ResourceExtList-r19` and
`supportedCSI-RS-ResourceListPerCC-r19`. -/
@[req "REQ-38331-6.3.3-022"]
def supportedCsiRsResourceExtAndPerCcReported (codebookTypeSupported singleCc
    extListInCodebookParametersPerBand extListInCodebookParametersPerBC
    listPerCcInCodebookParametersPerBand listPerCcInCodebookParametersPerBC : Bool) : Bool :=
  decide (CodebookReported codebookTypeSupported singleCc extListInCodebookParametersPerBand
      extListInCodebookParametersPerBC)
    && decide (CodebookReported codebookTypeSupported singleCc listPerCcInCodebookParametersPerBand
      listPerCcInCodebookParametersPerBC)

/-- The same for `supportedCSI-RS-ResourceHybridList-r19`. -/
@[req "REQ-38331-6.3.3-023"]
def supportedCsiRsResourceHybridListReported (codebookTypeSupported singleCc
    inCodebookParametersPerBand inCodebookParametersPerBC : Bool) : Bool :=
  decide (CodebookReported codebookTypeSupported singleCc inCodebookParametersPerBand
    inCodebookParametersPerBC)

/-- The UE supports the choice of one feature set per band when all are at the
same position of their `FeatureSetsPerBand`. -/
@[req "REQ-38331-6.3.3-024"]
def supportsCombination {α : Type} [BEq α] (perBand : List (List α)) (positions : Nat)
    (choice : List α) : Bool :=
  (List.range positions).any fun i => perBand.map (·[i]?) == choice.map some

#guard supportsCombination [[1, 2], [3, 4]] 2 [2, 4]
#guard !supportsCombination [[1, 2], [3, 4]] 2 [1, 4]

/-- Drop the entries that another entry covers. -/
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

/-- At least one `FeatureSetDownlinkPerCC-Id` for each carrier supported according
to `ca-BandwidthClassDL`, unless fewer are listed to add functionality. -/
@[req "REQ-38331-6.3.3-026"]
def enoughDownlinkPerCc (featureSetDownlinkPerCcIds carriersOfCaBandwidthClassDl : Nat)
    (additionalFunctionality : Bool) : Bool :=
  additionalFunctionality || carriersOfCaBandwidthClassDl ≤ featureSetDownlinkPerCcIds

/-- The same for `FeatureSetUplinkPerCC-Id` and `ca-BandwidthClassUL`. -/
@[req "REQ-38331-6.3.3-028"]
def enoughUplinkPerCc (featureSetUplinkPerCcIds carriersOfCaBandwidthClassUl : Nat)
    (additionalFunctionality : Bool) : Bool :=
  additionalFunctionality || carriersOfCaBandwidthClassUl ≤ featureSetUplinkPerCcIds

/-- Each configured downlink carrier follows one of the listed
`FeatureSetDownlinkPerCC-Id`. -/
@[req "REQ-38331-6.3.3-027"]
def downlinkCarriersAllowed (featureSetDownlinkPerCcIds configuredDownlinkCarriers : List Nat) :
    Bool :=
  configuredDownlinkCarriers.all featureSetDownlinkPerCcIds.contains

/-- Each configured uplink carrier follows one of the listed
`FeatureSetUplinkPerCC-Id`. -/
@[req "REQ-38331-6.3.3-029"]
def uplinkCarriersAllowed (featureSetUplinkPerCcIds configuredUplinkCarriers : List Nat) : Bool :=
  configuredUplinkCarriers.all featureSetUplinkPerCcIds.contains

theorem per_cc_order_irrelevant {ids ids' : List Nat} (h : ids.Perm ids') (c : List Nat) :
    downlinkCarriersAllowed ids c = downlinkCarriersAllowed ids' c := by
  unfold downlinkCarriersAllowed
  congr 1
  funext x
  rw [Bool.eq_iff_iff]
  simpa using h.mem_iff

/-- The per band value is further limited when both frequency ranges are
configured. -/
@[req "REQ-38331-6.3.3-030"]
def csiCapabilityLimit (servingCellsOnFr1AndFr2 : Bool)
    (perBandCsiValue fr1Fr2AddUeNrCapabilitiesCsiValue : Nat) : Nat :=
  if servingCellsOnFr1AndFr2 then min perBandCsiValue fr1Fr2AddUeNrCapabilitiesCsiValue
  else perBandCsiValue

theorem csi_capability_limit_le (b : Bool) (p r : Nat) : csiCapabilityLimit b p r ≤ p := by
  unfold csiCapabilityLimit
  split <;> omega

/-- The CSI fields of `Phy-ParametersFRX-Diff` are set only in the instance
inside `fr1-fr2-Add-UE-NR-Capabilities`. -/
@[req "REQ-38331-6.3.3-031"]
def csiFieldsOnlyInFr1Fr2Add (inFr1Fr2AddUeNrCapabilities setsCsiRsImReceptionForFeedback
    setsCsiRsProcFrameworkForSrs setsCsiReportFramework : Bool) : Bool :=
  inFr1Fr2AddUeNrCapabilities
    || !(setsCsiRsImReceptionForFeedback || setsCsiRsProcFrameworkForSrs || setsCsiReportFramework)

/-- `sl-ParametersEUTRA1`, `sl-ParametersEUTRA2` and `sl-ParametersEUTRA3`, in
that order: the fields of `SL-Parameters-v1430`, `-v1530` and `-v1540`
respectively, without the ones that are left out. -/
@[req "REQ-38331-6.3.3-033"]
def sidelinkContainer (v1430 v1530 v1540 : List String) :
    List String × List String × List String :=
  (v1430.filter fun f => f != "v2x-eNB-Scheduled-r14" && f != "V2X-SupportedBandCombination-r14",
    v1530.filter (· != "V2X-SupportedBandCombination-r1530"),
    v1540)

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

/-- Whether an FR2 band combination is reported. `covered` says that a reported
group 5 combination has the same or higher capabilities. -/
@[req "REQ-38331-6.3.3-034"]
def reportedFr2 (f : Filter) (covered : Bool) (c : Combination) : Bool :=
  if c.fr2Group == some 5 then f.fallbackGroup5
  else !(f.fallbackGroup5 && covered && (c.fr2Group == some 2 || c.fr2Group == some 3))

/-- What a band combination says about one kind of dual connectivity. -/
structure DcIndication where
  supportIndicated : Bool
  featureSetCombinations : List Nat
  deriving Repr, DecidableEq

/-- `includeNE-DC`: only with it does a UE that supports NE-DC indicate it in a
band combination and include the feature set combinations applicable to NE-DC. -/
@[req "REQ-38331-6.3.3-035"]
def neDcIndication (includeNeDc supportsNeDc : Bool) (neDcFeatureSetCombinations : List Nat) :
    DcIndication :=
  if includeNeDc && supportsNeDc then ⟨true, neDcFeatureSetCombinations⟩ else ⟨false, []⟩

/-- `includeNR-DC`: the same for NR-DC. -/
@[req "REQ-38331-6.3.3-037"]
def nrDcIndication (includeNrDc supportsNrDc : Bool) (nrDcFeatureSetCombinations : List Nat) :
    DcIndication :=
  if includeNrDc && supportsNrDc then ⟨true, nrDcFeatureSetCombinations⟩ else ⟨false, []⟩

/-- Whether support for UL Tx switching is indicated in a band combination:
asked for, supported, and the combination applies to inter-band UL carrier
aggregation, SUL or (NG)EN-DC. -/
@[req "REQ-38331-6.3.3-045"]
def indicatesUlTxSwitch (asked supported interBandUlCa sul enDc : Bool) : Bool :=
  asked && supported && (interBandUlCa || sul || enDc)

/-- What a band or feature set combination applies to. -/
structure Applicability where
  ca : Bool
  enDc : Bool
  neDc : Bool
  nrDc : Bool
  deriving Repr, DecidableEq

/-- A combination is included when one of its uses is reported: carrier
aggregation always, (NG)EN-DC unless omitted, NE-DC and NR-DC only on
request. -/
@[req "REQ-38331-6.3.3-040"]
def includesCombination (f : Filter) (a : Applicability) : Bool :=
  a.ca || (a.enDc && !f.omitEnDc) || (a.neDc && f.neDc) || (a.nrDc && f.nrDc)

#guard !includesCombination { omitEnDc := true } ⟨false, true, false, false⟩
#guard !includesCombination {} ⟨false, false, true, false⟩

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

/-- The power class for which the lower MSD capability is indicated, `none` if
none is. `filter` is `none` when the request does not ask for lower MSD, and
holds the requested power class if there is one; `supportsLowerMsd` says for
which power classes the UE supports it. -/
@[req "REQ-38331-6.3.3-038"]
def msdReport (filter : Option (Option Nat)) (highestSupported : Nat)
    (supportsLowerMsd : Nat → Bool) : Option Nat :=
  match filter with
  | none => none
  | some requested =>
    let powerClass := msdPowerClass requested highestSupported
    if supportsLowerMsd powerClass then some powerClass else none

/-- A band combination is reported for NR-DC with a requested cell grouping when
it has a band of the requested `mcg` list and a band of the requested `scg`
list, and the UE supports the former in the MCG and the latter in the SCG.
`supports` takes the MCG bands and the SCG bands. -/
@[req "REQ-38331-6.3.3-042" "REQ-38331-6.3.3-043"]
def reportableForNrDc (supports : List Nat → List Nat → Bool) (mcg scg bands : List Nat) : Bool :=
  let inMcg := bands.filter mcg.contains
  let inScg := bands.filter scg.contains
  !inMcg.isEmpty && !inScg.isEmpty && supports inMcg inScg

#guard reportableForNrDc (fun m s => m == [1, 7] && s == [78]) [1, 7, 41, 66] [78, 261] [1, 7, 78]
#guard !reportableForNrDc (fun _ _ => true) [1, 7, 41, 66] [78, 261] [1, 7]

/-- A cell grouping splits a pair of bands if only one of the two is in the
MCG. -/
def splits (mcg : List Nat) (a b : Nat) : Bool := mcg.contains a != mcg.contains b

/-- The groupings indicated are those that keep together the bands the UE only
supports in one cell group. -/
@[req "REQ-38331-6.3.3-044"]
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

/-- `qoe-AreaScope`: an application layer session that starts in the configured
area, or in any cell without one, starts the application layer measurement. -/
@[req "REQ-38331-6.3.4-001"]
def appLayerMeasurementStarts (appLayerSessionStarts : Bool) (qoeAreaScope : Option (List Nat))
    (cell : Nat) : Bool :=
  appLayerSessionStarts && qoeAreaScope.all (·.contains cell)

structure RanVisible where
  playoutDelayForMediaStartup : Bool := false
  deriving Repr, DecidableEq

structure AppMeas where
  ranVisible : Option RanVisible := none
  sessionStatus : Option Bool := none
  deriving Repr, DecidableEq

@[req "REQ-38331-6.3.4-003"]
def rrcSegAllowedSrb4Valid (rrcSegAllowedSRB4 ueSupportsMeasurementReportAppLayerSegmentation : Bool) :
    Bool :=
  !rrcSegAllowedSRB4 || ueSupportsMeasurementReportAppLayerSegmentation

@[req "REQ-38331-6.3.4-004"]
def rrcSegAllowedSrb5Valid (rrcSegAllowedSRB5 ueSupportsMeasurementReportAppLayerSegmentation : Bool) :
    Bool :=
  !rrcSegAllowedSRB5 || ueSupportsMeasurementReportAppLayerSegmentation

structure AppReport where
  ranVisible : Bool
  sessionStatus : Bool
  playoutDelay : Bool
  deriving Repr, DecidableEq

/-- What the UE reports under a configuration. `startOrStop` says that the
measurement session starts or stops. -/
@[req "REQ-38331-6.3.4-002" "REQ-38331-6.3.4-005" "REQ-38331-6.3.4-006"
  "REQ-38331-6.3.4-007"]
def reported (c : AppMeas) (startOrStop : Bool) : AppReport :=
  { ranVisible := c.ranVisible.isSome,
    sessionStatus := c.sessionStatus == some true && startOrStop,
    playoutDelay := c.ranVisible.any (·.playoutDelayForMediaStartup) }

theorem no_status_when_false (c : AppMeas) (e : Bool) (h : c.sessionStatus = some false) :
    (reported c e).sessionStatus = false := by
  simp [reported, h]

/-! ## Area, neighbour and other configuration (6.3.4) -/

/-- `eutra-PresenceAntennaPort1`: the number of cell-specific antenna ports the
UE may assume at least, for each neighbouring cell. -/
@[req "REQ-38331-6.3.4-010"]
def minCrsPortsPerNeighbourCell (presenceAntennaPort1 : Bool) (neighbouringCells : List Nat) :
    List (Nat × Nat) :=
  neighbouringCells.map fun cell => (cell, if presenceAntennaPort1 then 2 else 1)

structure SmtcAndGapAssistance where
  closestReferenceLocations : List Nat
  deriving Repr, DecidableEq

/-- `closestLocsToReport`: in RRC_CONNECTED the UE indicates that many reference
locations, closest first, for assisted SMTC and measurement gap configuration. -/
@[req "REQ-38331-6.3.4-011"]
def smtcAndGapAssistance (rrcConnected : Bool) (closestLocsToReport : Nat)
    (referenceLocations : List Nat) (distanceTo : Nat → Nat) : Option SmtcAndGapAssistance :=
  let byDistance := referenceLocations.mergeSort fun a b => distanceTo a ≤ distanceTo b
  if rrcConnected then some ⟨byDistance.take closestLocsToReport⟩ else none

structure PduSessionUlTraffic where
  pduSessionId : Nat
  qfiToReportUlTrafficInfoList : List Nat
  deriving Repr, DecidableEq

structure UlTrafficInfo where
  pduSessionId : Nat
  qfi : Nat
  deriving Repr, DecidableEq

/-- UL traffic information is reported for the listed QFIs of the listed PDU
sessions. -/
@[req "REQ-38331-6.3.4-012" "REQ-38331-6.3.4-013"]
def ulTrafficInfoReported (pduSessionsToReportUlTrafficInfoList : List PduSessionUlTraffic) :
    List UlTrafficInfo :=
  pduSessionsToReportUlTrafficInfoList.flatMap fun session =>
    session.qfiToReportUlTrafficInfoList.map fun qfi =>
      { pduSessionId := session.pduSessionId, qfi := qfi }

/-- `sourceDAPS-FailureReporting`: the SHR for a DAPS handover. -/
@[req "REQ-38331-6.3.4-014"]
def shrForSourceDapsFailure (sourceDapsFailureReporting dapsHandoverCompletedSuccessfully
    rlfInSourcePCellWhileExecutingDapsHandover : Bool) : Bool :=
  sourceDapsFailureReporting && dapsHandoverCompletedSuccessfully &&
    rlfInSourcePCellWhileExecutingDapsHandover

/-- `scgActiveDuration` of the visited cell list saturates at 4095 s. -/
@[req "REQ-38331-6.3.4-015"]
def scgActiveDuration (durationOfScgActivationSeconds : Nat) : Nat :=
  min durationOfScgActivationSeconds 4095

/-- `timeSpent` of the visited cell list saturates at 4095 s. -/
@[req "REQ-38331-6.3.4-016"]
def timeSpent (durationOfStaySeconds : Nat) : Nat := min durationOfStaySeconds 4095

theorem scgActiveDuration_fits (s : Nat) : scgActiveDuration s < 4096 := by
  unfold scgActiveDuration
  omega

theorem timeSpent_fits (s : Nat) : timeSpent s < 4096 := by
  unfold timeSpent
  omega

#guard minCrsPortsPerNeighbourCell true [7] = [(7, 2)]
#guard smtcAndGapAssistance true 2 [30, 10, 20] id = some { closestReferenceLocations := [10, 20] }

end FiveGLean.TS38331.FieldCaps
