/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38321.RandomAccess

/-!
# TS 38.331 clause 6.3.2: random access configuration fields

The values a UE uses when a field of the 2-step or 4-step random access
configuration is absent, and what the network may configure.

The 2-step parameters follow one rule: the value of the field itself, else
that of `RACH-ConfigCommon` in the same `AdditionalRACH-Config`, or, for a
configuration directly in a BWP, that of the 4-step configuration of the BWP.
-/

namespace FiveGLean.TS38331.FieldRach

open FiveGLean.Spec

/-! ## The fallback chain of the 2-step parameters -/

structure Sources (α : Type) where
  /-- The field in `RACH-ConfigGenericTwoStepRA`. -/
  own : Option α := none
  /-- Whether the configuration is part of an `AdditionalRACH-Config`. -/
  additional : Bool := false
  /-- The value in `RACH-ConfigCommon` of the same `AdditionalRACH-Config`. -/
  sameAdditional : Option α := none
  /-- The value in the 4-step `RACH-ConfigGeneric` of the BWP. -/
  bwp : Option α := none

/-- The field's own value, else that of `RACH-ConfigCommon` in the same
`AdditionalRACH-Config`, or of the 4-step configuration of the BWP. -/
def resolve {α : Type} (s : Sources α) : Option α :=
  s.own.orElse fun _ => if s.additional then s.sameAdditional else s.bwp

theorem own_value_wins {α : Type} (s : Sources α) (v : α) (h : s.own = some v) :
    resolve s = some v := by simp [resolve, h]

theorem additional_never_uses_bwp {α : Type} (s : Sources α) (h : s.own = none)
    (ha : s.additional = true) : resolve s = s.sameAdditional := by simp [resolve, h, ha]

theorem plain_uses_bwp {α : Type} (s : Sources α) (h : s.own = none) (ha : s.additional = false) :
    resolve s = s.bwp := by simp [resolve, h, ha]

/-- `msgA-PreamblePowerRampingStep` as the UE applies it. -/
@[req "REQ-38331-6.3.2-342" "REQ-38331-6.3.2-343"]
def usedMsgAPreamblePowerRampingStep {α : Type} (msgAPreamblePowerRampingStep : Option α)
    (inAdditionalRachConfig : Bool)
    (rampingStepOfRachConfigCommonInSameAdditional
      powerRampingStepOfRachConfigGenericInBwp : Option α) : Option α :=
  resolve { own := msgAPreamblePowerRampingStep, additional := inAdditionalRachConfig,
            sameAdditional := rampingStepOfRachConfigCommonInSameAdditional,
            bwp := powerRampingStepOfRachConfigGenericInBwp }

/-- `msgA-PRACH-ConfigurationIndex` as the UE applies it. -/
@[req "REQ-38331-6.3.2-348" "REQ-38331-6.3.2-349"]
def usedMsgAPrachConfigurationIndex {α : Type} (msgAPrachConfigurationIndex : Option α)
    (inAdditionalRachConfig : Bool)
    (indexOfRachConfigCommonInSameAdditional
      prachConfigurationIndexOfFourStepInBwp : Option α) : Option α :=
  resolve { own := msgAPrachConfigurationIndex, additional := inAdditionalRachConfig,
            sameAdditional := indexOfRachConfigCommonInSameAdditional,
            bwp := prachConfigurationIndexOfFourStepInBwp }

/-- `msgA-RO-FDM` as the UE applies it. -/
@[req "REQ-38331-6.3.2-352" "REQ-38331-6.3.2-353"]
def usedMsgARoFdm {α : Type} (msgARoFdm : Option α)
    (inAdditionalRachConfig : Bool)
    (msg1FdmOfRachConfigCommonInSameAdditional
      msg1FdmOfRachConfigGenericInBwp : Option α) : Option α :=
  resolve { own := msgARoFdm, additional := inAdditionalRachConfig,
            sameAdditional := msg1FdmOfRachConfigCommonInSameAdditional,
            bwp := msg1FdmOfRachConfigGenericInBwp }

/-- `msgA-RO-FrequencyStart` as the UE applies it. -/
@[req "REQ-38331-6.3.2-355" "REQ-38331-6.3.2-356"]
def usedMsgARoFrequencyStart {α : Type} (msgARoFrequencyStart : Option α)
    (inAdditionalRachConfig : Bool)
    (msg1FrequencyStartOfRachConfigCommonInSameAdditional
      msg1FrequencyStartOfRachConfigGenericInBwp : Option α) : Option α :=
  resolve { own := msgARoFrequencyStart, additional := inAdditionalRachConfig,
            sameAdditional := msg1FrequencyStartOfRachConfigCommonInSameAdditional,
            bwp := msg1FrequencyStartOfRachConfigGenericInBwp }

/-- `msgA-ZeroCorrelationZoneConfig` as the UE applies it. -/
@[req "REQ-38331-6.3.2-358" "REQ-38331-6.3.2-359"]
def usedMsgAZeroCorrelationZoneConfig {α : Type} (msgAZeroCorrelationZoneConfig : Option α)
    (inAdditionalRachConfig : Bool)
    (zoneOfRachConfigCommonInSameAdditional
      zeroCorrelationZoneConfigOfRachConfigGenericInBwp : Option α) : Option α :=
  resolve { own := msgAZeroCorrelationZoneConfig, additional := inAdditionalRachConfig,
            sameAdditional := zoneOfRachConfigCommonInSameAdditional,
            bwp := zeroCorrelationZoneConfigOfRachConfigGenericInBwp }

/-- `preambleTransMax` of the 2-step configuration as the UE applies it. -/
@[req "REQ-38331-6.3.2-361" "REQ-38331-6.3.2-362"]
def usedTwoStepPreambleTransMax {α : Type} (preambleTransMax : Option α)
    (inAdditionalRachConfig : Bool)
    (preambleTransMaxOfRachConfigCommonInSameAdditional
      preambleTransMaxOfRachConfigGenericInBwp : Option α) : Option α :=
  resolve { own := preambleTransMax, additional := inAdditionalRachConfig,
            sameAdditional := preambleTransMaxOfRachConfigCommonInSameAdditional,
            bwp := preambleTransMaxOfRachConfigGenericInBwp }

/-- The contention resolution timer of fallback RAR: an absent value in an
`AdditionalRACH-Config` is that of its `RACH-ConfigCommon`. -/
@[req "REQ-38331-6.3.2-325"]
def usedRaContentionResolutionTimer {α : Type} (raContentionResolutionTimer : Option α)
    (inAdditionalRachConfig : Bool) (timerOfRachConfigCommonInSameAdditional : Option α) :
    Option α :=
  raContentionResolutionTimer.orElse fun _ =>
    if inAdditionalRachConfig then timerOfRachConfigCommonInSameAdditional else none

/-- An absent `msgA-PreambleReceivedTargetPower` is
`preambleReceivedTargetPower` of `RACH-ConfigGeneric` in the BWP. -/
@[req "REQ-38331-6.3.2-346"]
def usedMsgAPreambleReceivedTargetPower {α : Type} (msgAPreambleReceivedTargetPower : Option α)
    (preambleReceivedTargetPowerOfRachConfigGenericInBwp : α) : α :=
  msgAPreambleReceivedTargetPower.getD preambleReceivedTargetPowerOfRachConfigGenericInBwp

/-! ## When 2-step fields may be present -/

structure TwoStepContext where
  fourStepConfigured : Bool
  separateOccasions : Bool
  deriving Repr, DecidableEq

/-- A field that may be present only without 4-step RA in the BWP, or with
separate RACH occasions. -/
def allowedWithSeparateOccasions (present : Bool) (c : TwoStepContext) : Bool :=
  !present || !c.fourStepConfigured || c.separateOccasions

theorem allowed_only_if (present : Bool) (c : TwoStepContext) :
    allowedWithSeparateOccasions present c = true ↔
      (present = true → c.fourStepConfigured = false ∨ c.separateOccasions = true) := by
  obtain ⟨f, s⟩ := c
  cases present <;> cases f <;> cases s <;> simp [allowedWithSeparateOccasions]

/-- `msgA-PreamblePowerRampingStep` may be present only without 4-step RA in the
BWP, or with separate RACH occasions. -/
@[req "REQ-38331-6.3.2-344"]
def msgAPreamblePowerRampingStepValid (msgAPreamblePowerRampingStep : Option Nat) (c : TwoStepContext) : Bool :=
  allowedWithSeparateOccasions msgAPreamblePowerRampingStep.isSome c

/-- `msgA-PRACH-ConfigurationIndex` may be present only without 4-step RA in the
BWP, or with separate RACH occasions. -/
@[req "REQ-38331-6.3.2-351"]
def msgAPrachConfigurationIndexValid (msgAPrachConfigurationIndex : Option Nat) (c : TwoStepContext) : Bool :=
  allowedWithSeparateOccasions msgAPrachConfigurationIndex.isSome c

/-- `msgA-RO-FDM` may be present only without 4-step RA in the
BWP, or with separate RACH occasions. -/
@[req "REQ-38331-6.3.2-354"]
def msgARoFdmValid (msgARoFdm : Option Nat) (c : TwoStepContext) : Bool :=
  allowedWithSeparateOccasions msgARoFdm.isSome c

/-- `msgA-RO-FrequencyStart` may be present only without 4-step RA in the
BWP, or with separate RACH occasions. -/
@[req "REQ-38331-6.3.2-357"]
def msgARoFrequencyStartValid (msgARoFrequencyStart : Option Nat) (c : TwoStepContext) : Bool :=
  allowedWithSeparateOccasions msgARoFrequencyStart.isSome c

/-- `msgA-ZeroCorrelationZoneConfig` may be present only without 4-step RA in the
BWP, or with RACH occasions separate from those of 4-step RA. -/
@[req "REQ-38331-6.3.2-360"]
def zeroCorrelationZoneValid (msgAZeroCorrelationZoneConfig : Option Nat)
    (c : TwoStepContext) : Bool :=
  allowedWithSeparateOccasions msgAZeroCorrelationZoneConfig.isSome c

#guard !zeroCorrelationZoneValid (some 1) ⟨true, false⟩
#guard zeroCorrelationZoneValid none ⟨true, false⟩

/-- `msgA-PreambleReceivedTargetPower` may be present only without 4-step RA. -/
@[req "REQ-38331-6.3.2-347"]
def msgAPreambleReceivedTargetPowerAllowed (msgAPreambleReceivedTargetPower : Option Int)
    (c : TwoStepContext) : Bool :=
  msgAPreambleReceivedTargetPower.isNone || !c.fourStepConfigured

/-! ## Power and indices -/

/-- `preambleReceivedTargetPower` is configured in multiples of 2 dBm. -/
@[req "REQ-38331-6.3.2-338"]
def validPreambleReceivedTargetPower (preambleReceivedTargetPower : Int) : Bool :=
  preambleReceivedTargetPower % 2 == 0

/-- `msgA-PreambleReceivedTargetPower` is configured in multiples of 2 dBm. -/
@[req "REQ-38331-6.3.2-345"]
def validMsgAPreambleReceivedTargetPower (msgAPreambleReceivedTargetPower : Int) : Bool :=
  msgAPreambleReceivedTargetPower % 2 == 0

@[req "REQ-38331-6.3.2-337"]
def usedPrachConfigurationIndex (prachConfigurationIndex : Nat)
    (prachConfigurationIndexV1610 : Option Nat) : Nat :=
  prachConfigurationIndexV1610.getD prachConfigurationIndex

theorem extended_replaces_base (b v : Nat) : usedPrachConfigurationIndex b (some v) = v := rfl

/-- A `msgA-PRACH-ConfigurationIndex` of 256 to 262 counts as
`prach-ConfigurationIndex-v1610` being configured. -/
@[req "REQ-38331-6.3.2-350"]
def prachIndexV1610ConsideredConfigured (msgAPrachConfigurationIndex : Nat) : Bool :=
  decide (256 ≤ msgAPrachConfigurationIndex ∧ msgAPrachConfigurationIndex ≤ 262)

/-- With `ra-ResponseWindow-v1610` or `-v1700` the field without suffix is
ignored. -/
@[req "REQ-38331-6.3.2-340"]
def usedRaResponseWindow (raResponseWindow : Nat)
    (raResponseWindowV1610 raResponseWindowV1700 : Option Nat) : Nat :=
  (raResponseWindowV1700.orElse fun _ => raResponseWindowV1610).getD raResponseWindow

/-- `preambleTransMax` of a `rach-ConfigGeneric` in an `EarlyUL-SyncConfig` is
ignored. -/
@[req "REQ-38331-6.3.2-339"]
def preambleTransMaxOutsideEarlyUlSync {α : Type} (rachConfigGenericInEarlyUlSyncConfig : Bool)
    (preambleTransMax : Option α) : Option α :=
  if rachConfigGenericInEarlyUlSyncConfig then none else preambleTransMax

/-- `ra-ResponseWindow` of a `rach-ConfigGeneric` in an `EarlyUL-SyncConfig` is
ignored. -/
@[req "REQ-38331-6.3.2-341"]
def raResponseWindowOutsideEarlyUlSync {α : Type} (rachConfigGenericInEarlyUlSyncConfig : Bool)
    (raResponseWindow : Option α) : Option α :=
  if rachConfigGenericInEarlyUlSyncConfig then none else raResponseWindow

/-! ## Common configuration -/

/-- A total number of preambles is a multiple of the number of SSBs per RACH
occasion, if that is configured. The number of SSBs is given in eighths, as it
goes from 1/8 to 16. -/
@[req "REQ-38331-6.3.2-322" "REQ-38331-6.3.2-334"]
def multipleOfSsbPerOccasion (totalNumberOfRaPreambles : Nat)
    (ssbEighthsPerOccasion : Option Nat) : Bool :=
  ssbEighthsPerOccasion.all fun n => totalNumberOfRaPreambles * 8 % n == 0

#guard multipleOfSsbPerOccasion 63 (some 1)
#guard !multipleOfSsbPerOccasion 63 (some 16)
#guard multipleOfSsbPerOccasion 64 (some 128)

/-- A 2-step preamble count leaves the contention-based 4-step ones free. -/
@[req "REQ-38331-6.3.2-323"]
def validTwoStepPreambles (twoStepPreambles preamblesPerSsb fourStepCbPreamblesPerSsb : Nat) :
    Bool :=
  decide (twoStepPreambles + fourStepCbPreamblesPerSsb ≤ preamblesPerSsb)

theorem two_step_and_four_step_fit (n p f : Nat) (h : validTwoStepPreambles n p f = true) :
    n ≤ p - f := by
  simp [validTwoStepPreambles] at h
  omega

/-- The length of the root sequence is that of the preamble format of the
dedicated `prach-ConfigurationIndex`, when one is configured. -/
@[req "REQ-38331-6.3.2-318"]
def rootLengthValid (prachRootSequenceLength : Nat)
    (lengthOfDedicatedPrachConfigurationIndex : Option Nat) : Bool :=
  lengthOfDedicatedPrachConfigurationIndex.all (prachRootSequenceLength == ·)

@[req "REQ-38331-6.3.2-319"]
def rootSequenceIndex (prachRootSequenceIndex : Nat) (prachRootSequenceIndexR16 : Option Nat) :
    Nat :=
  prachRootSequenceIndexR16.getD prachRootSequenceIndex

/-- The two groups of contention-based preambles. -/
inductive Group where
  | a
  | b
  deriving Repr, DecidableEq

/-- Group A is used below the transport block size threshold and group B only
above it: at the threshold itself the group is still A (TS 38.321 clause 5.1.2). -/
@[req "REQ-38331-6.3.2-140" "REQ-38331-6.3.2-320" "REQ-38331-6.3.2-327"]
def preambleGroup (bits threshold : Nat) : Group := if threshold < bits then .b else .a

/-- The SS blocks used for path loss and (re)transmission are those above the
RSRP threshold. -/
def eligibleSsbs (threshold : Int) (measured : List (Nat × Int)) : List Nat :=
  (measured.filter fun m => decide (m.2 > threshold)).map (·.1)

theorem eligible_above (t : Int) (m : List (Nat × Int)) :
    ∀ i ∈ eligibleSsbs t m, ∃ p, (i, p) ∈ m ∧ t < p := by
  intro i hi
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
  obtain ⟨hm, hp⟩ := List.mem_filter.mp hx
  exact ⟨x.2, hm, by simpa using hp⟩

/-- The SS blocks that satisfy the threshold, each with its PRACH resource, as
offered for path loss estimation and for (re)transmission. -/
structure SsbSelection (α : Type) where
  pathlossEstimation : List (Nat × α)
  transmission : List (Nat × α)
  deriving Repr, DecidableEq

/-- The UE may select an SS block and its PRACH resource, for path loss
estimation and (re)transmission, among the SS blocks above the threshold. -/
@[req "REQ-38331-6.3.2-141" "REQ-38331-6.3.2-321" "REQ-38331-6.3.2-324"]
def ssbSelection {α : Type} (threshold : Int) (measured : List (Nat × Int))
    (prachResource : Nat → α) : SsbSelection α :=
  let eligible := (eligibleSsbs threshold measured).map fun ssb => (ssb, prachResource ssb)
  { pathlossEstimation := eligible, transmission := eligible }

/-- An absent parameter of `separateMsgA-PUSCH-Config` is that of
`RACH-ConfigCommonTwoStepRA` of the BWP that includes the
`FeatureCombinationPreambles`. -/
@[req "REQ-38331-6.3.2-142"]
def separateMsgAParameter {α : Type} (separateMsgAPuschConfig : Option α)
    (twoStepRaOfBwpWithFeaturePreambles : α) : α :=
  separateMsgAPuschConfig.getD twoStepRaOfBwpWithFeaturePreambles

/-! ## Dedicated configuration (CFRA) -/

/-- A contention free resource on a CSI-RS. -/
structure CfraCsiRsResource where
  csiRs : Nat
  raOccasionList : List Nat
  raPreambleIndex : Nat
  deriving Repr, DecidableEq

/-- A contention free resource on an SSB. -/
structure CfraSsbResource where
  ssb : Nat
  raPreambleIndex : Nat
  deriving Repr, DecidableEq

/-- The RA occasions of contention free random access after the UE selects the
candidate beam identified by a CSI-RS. -/
@[req "REQ-38331-6.3.2-328"]
def cfraRaOccasions (cfraCsiRsResources : List CfraCsiRsResource)
    (selectedCandidateCsiRs : Nat) : Option (List Nat) :=
  (cfraCsiRsResources.find? (·.csiRs == selectedCandidateCsiRs)).map (·.raOccasionList)

/-- The preamble of contention free random access after the UE selects the
candidate beam identified by an SSB. -/
@[req "REQ-38331-6.3.2-336"]
def cfraRaPreambleIndex (cfraSsbResources : List CfraSsbResource)
    (selectedCandidateSsb : Nat) : Option Nat :=
  (cfraSsbResources.find? (·.ssb == selectedCandidateSsb)).map (·.raPreambleIndex)

#guard cfraRaOccasions [⟨3, [1, 2], 7⟩] 3 = some [1, 2]
#guard cfraRaPreambleIndex [⟨4, 9⟩] 4 = some 9

structure RachGeneric where
  preambleReceivedTargetPower : Int
  preambleTransMax : Nat
  powerRampingStep : Nat
  raResponseWindow : Nat
  /-- The other fields. -/
  others : Nat
  deriving Repr, DecidableEq

/-- Of the `rach-ConfigGeneric` of CFRA, the target power, the maximum number of
transmissions, the ramping step and the response window are ignored in favour of
those of `RACH-ConfigCommon`. -/
@[req "REQ-38331-6.3.2-330"]
def cfraGeneric (dedicated common : RachGeneric) : RachGeneric :=
  { dedicated with
    preambleReceivedTargetPower := common.preambleReceivedTargetPower,
    preambleTransMax := common.preambleTransMax,
    powerRampingStep := common.powerRampingStep,
    raResponseWindow := common.raResponseWindow }

/-- With `msg1-RepetitionNum` in CFRA the UE ignores
`ra-ssb-OccasionMaskIndex`. -/
@[req "REQ-38331-6.3.2-329"]
def usedRaSsbOccasionMaskIndex (msg1RepetitionNumInCfra raSsbOccasionMaskIndex : Option Nat) :
    Option Nat :=
  if msg1RepetitionNumInCfra.isSome then none else raSsbOccasionMaskIndex

/-- The PRACH occasion type of a procedure: the MAC selection (TS 38.321
clause 5.1.1), told whether `ra-OccasionType` applies, which it does only for
an SBFD aware UE. -/
@[req "REQ-38331-6.3.2-331" "REQ-38331-6.3.2-004"]
def cfraRoType (trig : TS38321.RaTrigger) (facts : TS38321.RaInitFacts)
    (occasionType sbfdAware : Bool) : TS38321.RoType :=
  TS38321.initialRoType trig { facts with occasionTypeSbfd := occasionType && sbfdAware }

/-- Without `ra-OccasionType`, contention-free access at reconfiguration with
sync uses the first PRACH occasions. -/
@[req "REQ-38331-6.3.2-332"]
theorem cfraRoType_absent (facts : TS38321.RaInitFacts) (sbfdAware : Bool)
    (h : facts.reconfCfra4 = true) (hl : facts.ltmCeCfra = false) :
    cfraRoType .reconfWithSync facts false sbfdAware = .first := by
  simp [cfraRoType, TS38321.initialRoType, h, hl]

/-- The same for contention-free access at beam failure recovery. -/
@[req "REQ-38331-6.3.2-005"]
theorem cfraRoType_absent_bfr (facts : TS38321.RaInitFacts) (sbfdAware : Bool)
    (h : facts.bfrCfra4 = true) (hl : facts.ltmCeCfra = false) :
    cfraRoType .spCellBfr facts false sbfdAware = .first := by
  simp [cfraRoType, TS38321.initialRoType, h, hl]

/-- Without `totalNumberOfRA-Preambles` in CFRA but with `occasions`, all 64
preambles serve random access. -/
@[req "REQ-38331-6.3.2-333"]
def usedCfraTotalNumberOfRaPreambles (totalNumberOfRaPreambles : Option Nat)
    (occasionsPresent : Bool) : Option Nat :=
  if totalNumberOfRaPreambles.isSome then totalNumberOfRaPreambles
  else if occasionsPresent then some 64 else none

/-- In contention free 2-step random access an absent
`msgA-PUSCH-Resource-Index` is 0. -/
@[req "REQ-38331-6.3.2-335"]
def usedMsgAPuschResourceIndex (contentionFreeTwoStepRa : Bool)
    (msgAPuschResourceIndex : Option Nat) : Option Nat :=
  if contentionFreeTwoStepRa then some (msgAPuschResourceIndex.getD 0)
  else msgAPuschResourceIndex

/-! ## MsgA PUSCH -/

/-- Without `msgA-PUSCH-Config` for the selected UL BWP, that of the initial UL
BWP is used. -/
@[req "REQ-38331-6.3.2-210"]
def msgAPuschConfig {α : Type} (selected initial : Option α) : Option α := selected.or initial

/-- The MsgA PUSCH resources for preambles group A: those of the selected UL BWP,
else those for group A of the initial UL BWP, or of the RedCap-specific initial
UL BWP for (e)RedCap UEs when configured. -/
@[req "REQ-38331-6.3.2-212"]
def msgAGroupAResources {α : Type}
    (groupAOfSelectedUlBwp groupAOfInitialUlBwp groupAOfRedCapInitialUlBwp : Option α)
    (redCapOrERedCapUe : Bool) : Option α :=
  groupAOfSelectedUlBwp.orElse fun _ =>
    if redCapOrERedCapUe then groupAOfRedCapInitialUlBwp.orElse fun _ => groupAOfInitialUlBwp
    else groupAOfInitialUlBwp

theorem selected_bwp_wins {α : Type} (i r : Option α) (u : Bool) (v : α) :
    msgAGroupAResources (some v) i r u = some v := rfl

/-- MsgA uses the PUSCH resources of the preamble group. -/
@[req "REQ-38331-6.3.2-211" "REQ-38331-6.3.2-213"]
def msgAResourcesFor {α : Type} (preamblesGroup : Group)
    (msgAPuschResourceGroupA msgAPuschResourceGroupB : α) : α :=
  match preamblesGroup with
  | .a => msgAPuschResourceGroupA
  | .b => msgAPuschResourceGroupB

/-- Without `mappingTypeMsgA-PUSCH`, the mapping type of the time domain
allocation applies. -/
@[req "REQ-38331-6.3.2-214"]
def msgAMappingType {α : Type} (configured : Option α) (ofTimeDomainAllocation : α) : α :=
  configured.getD ofTimeDomainAllocation

/-- The time domain allocation of MsgA PUSCH: `msgA-PUSCH-TimeDomainAllocation`,
else `startSymbolAndLengthMsgA-PO`. -/
@[req "REQ-38331-6.3.2-216" "REQ-38331-6.3.2-217" "REQ-38331-6.3.2-218"]
def msgATimeDomain {α : Type} (timeDomainAllocation startSymbolAndLength : Option α) : Option α :=
  timeDomainAllocation.or startSymbolAndLength

/-- The alpha of MsgA PUSCH in hundredths (`alpha1` is 100, `alpha04` is 40):
`msgA-Alpha`, else `msg3-Alpha` if configured, else 1. -/
@[req "REQ-38331-6.3.2-215"]
def msgAAlpha (msgA msg3 : Option Nat) : Nat := (msgA.orElse fun _ => msg3).getD 100

/-! ## Examples -/

#guard resolve ({ bwp := some 3 } : Sources Nat) = some 3
#guard resolve ({ additional := true, bwp := some 3 } : Sources Nat) = none
#guard !msgAPreambleReceivedTargetPowerAllowed (some 1) ⟨true, true⟩
#guard allowedWithSeparateOccasions true ⟨true, true⟩
#guard preambleGroup 100 200 = .a
#guard preambleGroup 200 200 = .a
#guard preambleGroup 201 200 = .b
#guard msgAAlpha none none = 100
#guard msgAAlpha none (some 40) = 40

end FiveGLean.TS38331.FieldRach
