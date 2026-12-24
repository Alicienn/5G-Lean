/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.321 clause 5.1: Random Access, definitions and decisions

In plain words: when a UE has no uplink resources or no uplink timing, it
shouts a short signature (a preamble) on a shared radio resource (a PRACH
occasion). If nobody answers it shouts louder (power ramping) and waits a
random time after a "busy" answer (backoff). This module holds the
variables of the procedure, the executable formulas (RA-RNTI, MSGB-RNTI,
backoff table, target power) and the decision rules that pick the Random
Access type, the carrier, the preamble and its group. The procedure itself,
with its timers and failure handling, is in `FiveGLean.TS38321.RaProcedure`.

Modelling choices (see also `docs/TS38321-proc.md`):

* Physical-layer events and measurements (RSRP above a threshold, the
  chosen SSB, the PRACH occasion, a random preamble index, a random backoff
  draw) are inputs, grouped in `RaSelFacts`. A choice that the specification
  leaves to the implementation ("select an SSB with SS-RSRP above ...") is
  made by the environment and passed in.
* RRC configuration is the plain structure `RaConfig`, filled for the
  selected set of Random Access resources.
* Powers are integers in dB or dBm. The backoff is kept in units of 0.01 ms
  (the Table 7.2-1 value in ms multiplied by SCALING_FACTOR_BI in percent),
  so the product is exact.
* Not modelled (listed in `docs/TS38321-proc.md`): Msg1/Msg3 repetition and
  the feature-combination selection of clauses 5.1.1b to 5.1.1d, switching of
  the RO type after `preambleTransMaxRO-Type`, NTN start offsets of the
  timers, and the LTM candidate cell variants.
-/

namespace FiveGLean.TS38321

open FiveGLean.Spec

/-! ## Basic types -/

/-- RA_TYPE (clause 5.1.1). -/
inductive RaType where
  | fourStep
  | twoStep
  deriving Repr, DecidableEq, Inhabited

/-- RO_TYPE: first or second PRACH occasions (clause 5.1.1, SBFD). -/
inductive RoType where
  | first
  | second
  deriving Repr, DecidableEq, Inhabited

/-- Uplink carrier: normal or supplementary (clause 5.1.1). -/
inductive RaCarrier where
  | nul
  | sul
  deriving Repr, DecidableEq, Inhabited

/-- Random Access Preambles group (clauses 5.1.2, 5.1.2a). -/
inductive RaGroup where
  | a
  | b
  deriving Repr, DecidableEq, Inhabited

/-- What initiated the Random Access procedure (clause 5.1). `pdcchOrder`
carries the `ra-PreambleIndex` of the order (`0` is `0b000000`: contention
based). `other` stands for the events that RRC or the MAC entity itself
initiate and that clause 5.1 does not distinguish (initial access, uplink
data arrival, scheduling request failure, ...). -/
inductive RaTrigger where
  | pdcchOrder (preambleIndex : Nat)
  | siRequest
  | sib1Request
  | spCellBfr
  | bfrBothSets
  | reconfWithSync
  | scgActivation
  /-- LTM cell switch (clause 5.1.1b): contention-free resources may come from
  the (Enhanced) LTM Cell Switch Command MAC CE. -/
  | ltmCellSwitch
  /-- Reconfiguration with sync for a DAPS handover (clause 5.1.6). -/
  | dapsHandover
  /-- PDCCH order for an LTM candidate cell; `retransmission`: the PDCCH order
  indicates preamble re-transmission rather than initial transmission
  (clauses 5.1.1 and 5.1.3); `preambleIndex`: its `ra-PreambleIndex`. -/
  | ltmCandidatePdcchOrder (retransmission : Bool) (preambleIndex : Nat)
  /-- SDT beam failure recovery (clause 5.27.1). -/
  | sdtBfr
  | other
  deriving Repr, DecidableEq, Inhabited

/-- Whether the procedure was initiated for beam failure recovery of an SpCell
(one BFD-RS set or both). -/
def RaTrigger.isBfr : RaTrigger → Bool
  | .spCellBfr | .bfrBothSets => true
  | _ => false

/-- Reconfiguration with sync, including the one of a DAPS handover (clause 5.1.6). -/
def RaTrigger.isReconfWithSync : RaTrigger → Bool
  | .reconfWithSync | .dapsHandover => true
  | _ => false

/-- The procedure was initiated for reconfiguration with sync not initiated for recovery using
an LTM candidate configuration, or for SCG activation (clause 5.1.1a). -/
def raDedicatedInit (trig : RaTrigger) (ltmRecovery : Bool) : Bool :=
  (trig.isReconfWithSync && !ltmRecovery) || trig == .scgActivation

/-! ## Features, sets of Random Access resources and Msg1 repetition
(clauses 5.1.1b to 5.1.1e) -/

/-- The features that a set of Random Access resources can be configured with
and that can be applicable to a Random Access procedure (clauses 5.1.1b and
5.1.1c). -/
inductive RaFeature where
  | eRedCap
  | redCap
  | slicing
  | sdt
  | msg3Repetition
  | msg1Repetition
  deriving Repr, DecidableEq, Inhabited

/-- A set of Random Access resources, as far as clauses 5.1.1b to 5.1.1d use
it. `featureCombination` is the identity of its `FeatureCombination` (none:
not configured); the flags are the indications `eRedCap`, `redCap`,
`smallData`, `NSAG-List`, `msg3-Repetitions` and `msg1-Repetitions`. A set
with `msg1Repetitions` is associated with one Msg1 repetition number. -/
structure RaSet where
  id : Nat := 0
  featureCombination : Option Nat := none
  eRedCap : Bool := false
  redCap : Bool := false
  smallData : Bool := false
  nsagList : List Nat := []
  msg3Repetitions : Bool := false
  msg1Repetitions : Bool := false
  msg1RepNum : Option Nat := none
  /-- `prach-ConfigurationIndex` of the set. -/
  prachConfigurationIndex : Nat := 0
  /-- The kinds of PRACH occasions (first, second) that the set provides. -/
  roTypes : List RoType := [.first]
  deriving Repr, DecidableEq, Inhabited

/-- The Msg1 repetition decision of clause 5.1.1b: whether Msg1 repetition is
applicable to the procedure and which repetition numbers the procedure
includes (the set of numbers that qualify, or the single number to use). -/
structure Msg1Rep where
  applicable : Bool := false
  numbers : List Nat := []
  deriving Repr, DecidableEq, Inhabited

/-- Partition parameters that are initialized from the selected set of Random
Access resources (clause 5.1.1 and clause 5.1.5). -/
structure RaPartition where
  startPreambleForThisPartition : Nat := 0
  numberOfPreamblesPerSSBForThisPartition : Nat := 0
  numberOfRaPreamblesGroupA : Nat := 0
  msg1RepetitionTimeOffsetRoGroup : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- The values that the RRC configuration of one set of Random Access
resources overrides (a `none` keeps the value of the common configuration). -/
structure RaSetParams where
  partition : RaPartition := {}
  powerRampingStep : Option Int := none
  msgAPowerRampingStep : Option Int := none
  preambleReceivedTargetPower : Option Int := none
  msgAPreambleReceivedTargetPower : Option Int := none
  preambleTransMax : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

/-! ## Executable formulas -/

/-- RA-RNTI (clause 5.1.3). `sId < 14`, `tId < 80`, `fId < 8`; `ulCarrier` is
0 for NUL and 1 for SUL. -/
def raRnti (sId tId fId ulCarrier : Nat) : Nat :=
  1 + sId + 14 * tId + 14 * 80 * fId + 14 * 80 * 8 * ulCarrier

/-- MSGB-RNTI (clause 5.1.3a): the RA-RNTI formula plus `14 * 80 * 8 * 2`. -/
@[req "REQ-38321-5.1.3-026"]
def msgbRnti (sId tId fId ulCarrier : Nat) : Nat :=
  1 + sId + 14 * tId + 14 * 80 * fId + 14 * 80 * 8 * ulCarrier + 14 * 80 * 8 * 2

/-- The index of a PRACH occasion, as used to compute the RNTIs. -/
structure RaOccasion where
  sId : Nat := 0
  tId : Nat := 0
  fId : Nat := 0
  deriving Repr, DecidableEq, Inhabited

def RaCarrier.id : RaCarrier → Nat
  | .nul => 0
  | .sul => 1

/-- Whether the occasion indices are inside their ranges (`s_id < 14`,
`t_id < 80`, `f_id < 8`). -/
def RaOccasion.Valid (o : RaOccasion) : Prop := o.sId < 14 ∧ o.tId < 80 ∧ o.fId < 8

instance (o : RaOccasion) : Decidable o.Valid := by unfold RaOccasion.Valid; infer_instance

/-- Backoff Parameter values of Table 7.2-1, in ms. Indices 14 and 15 are
reserved. -/
def backoffTableMs : Nat → Option Nat
  | 0 => some 5 | 1 => some 10 | 2 => some 20 | 3 => some 30 | 4 => some 40
  | 5 => some 60 | 6 => some 80 | 7 => some 120 | 8 => some 160 | 9 => some 240
  | 10 => some 320 | 11 => some 480 | 12 => some 960 | 13 => some 1920
  | _ => none

/-- PREAMBLE_BACKOFF in units of 0.01 ms for a Backoff Indicator `bi`:
Table 7.2-1 value multiplied by SCALING_FACTOR_BI (in percent). A reserved
index gives `none`. -/
def backoffFromBi (bi scalingPercent : Nat) : Option Nat :=
  (backoffTableMs bi).map (· * scalingPercent)

/-- A random backoff time "according to a uniform distribution between 0 and
PREAMBLE_BACKOFF" (clauses 5.1.4, 5.1.4a, 5.1.5): for a draw `u` uniform on a range that is a
multiple of `backoff + 1`, `u % (backoff + 1)` is uniform on `[0, backoff]`. -/
def randomBackoff (backoff u : Nat) : Nat := u % (backoff + 1)

/-- The random backoff time is always bounded by `PREAMBLE_BACKOFF`. -/
theorem randomBackoff_le (backoff u : Nat) : randomBackoff backoff u ≤ backoff :=
  Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))

/-- Reserved Backoff Indicator indices (14, 15) yield no backoff value. -/
theorem backoffFromBi_reserved (s : Nat) : backoffFromBi 14 s = none ∧ backoffFromBi 15 s = none :=
  ⟨rfl, rfl⟩

/-- Number of 1 ms ticks of a backoff given in units of 0.01 ms (rounded up). -/
def backoffTicks (centiMs : Nat) : Nat := (centiMs + 99) / 100

/-- PREAMBLE_RECEIVED_TARGET_POWER (clause 5.1.3):
`target + DELTA_PREAMBLE + (PREAMBLE_POWER_RAMPING_COUNTER - 1) * step
 + POWER_OFFSET_2STEP_RA + POWER_OFFSET_RO_TYPE`. -/
def receivedTargetPower (target delta : Int) (rampCounter : Nat) (step offset2 offsetRo : Int) :
    Int :=
  target + delta + ((rampCounter : Int) - 1) * step + offset2 + offsetRo

/-- MSGA preamble target power (clause 5.1.3a), without the two offsets. -/
def msgAReceivedTargetPower (target delta : Int) (rampCounter : Nat) (step : Int) : Int :=
  target + delta + ((rampCounter : Int) - 1) * step

/-- The amount of power ramping applied to the latest preamble, as indicated
to lower layers (clauses 5.1.4, 5.1.4a). -/
def rampingApplied (rampCounter : Nat) (step offset2 offsetRo : Int) : Int :=
  ((rampCounter : Int) - 1) * step + offset2 + offsetRo

theorem receivedTargetPower_first (target delta : Int) (step offset2 offsetRo : Int) :
    receivedTargetPower target delta 1 step offset2 offsetRo = target + delta + offset2 + offsetRo := by
  simp [receivedTargetPower]

/-- Each increment of the ramping counter raises the target power by one step. -/
theorem receivedTargetPower_succ (target delta : Int) (c : Nat) (step offset2 offsetRo : Int) :
    receivedTargetPower target delta (c + 1) step offset2 offsetRo =
      receivedTargetPower target delta c step offset2 offsetRo + step := by
  simp only [receivedTargetPower]
  have h : ((c + 1 : Nat) : Int) - 1 = ((c : Int) - 1) + 1 := by omega
  rw [h, Int.add_mul, Int.one_mul]; omega

/-- DELTA_PREAMBLE for the long preamble formats 0 to 3 (Table 7.3-1), in dB. -/
def deltaPreambleLong : Nat → Option Int
  | 0 => some 0 | 1 => some (-3) | 2 => some (-6) | 3 => some 0 | _ => none

/-- DELTA_PREAMBLE for the short preamble formats (Table 7.3-2), in dB, for
the sub-carrier spacing configuration `mu`. -/
def deltaPreambleShort (fmt : String) (mu : Nat) : Option Int :=
  let m : Int := (mu : Int)
  match fmt with
  | "A1" | "B1" => some (8 + 3 * m)
  | "A2" | "B2" | "C2" => some (5 + 3 * m)
  | "A3" | "B3" => some (3 + 3 * m)
  | "B4" => some (3 * m)
  | "C0" => some (11 + 3 * m)
  | _ => none

/-- A preamble format, as far as `DELTA_PREAMBLE` depends on it (clause 7.3): a long one (0 to
3), or a short one with its sub-carrier spacing configuration. -/
inductive PreambleFormat where
  | long (n : Nat)
  | short (fmt : String) (mu : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- `DELTA_PREAMBLE` selected according to clause 7.3 (Tables 7.3-1 and 7.3-2). -/
@[req "REQ-38321-5.1.3-004" "REQ-38321-5.1.3-019"]
def selectDeltaPreamble : PreambleFormat → Option Int
  | .long n => deltaPreambleLong n
  | .short fmt mu => deltaPreambleShort fmt mu

/-- RSRP thresholds of the Msg1 repetition numbers 2, 4 and 8
(`rsrp-ThresholdMsg1-RepetitionNumX` or `sbfd-RSRP-ThresholdMsg1-RepetitionNumX`),
in the unit of the RSRP of the downlink pathloss reference. -/
structure RepThr where
  n2 : Option Int := none
  n4 : Option Int := none
  n8 : Option Int := none
  deriving Repr, DecidableEq, Inhabited

/-- Facts for the decision on Msg3 and Msg1 repetition (clause 5.1.1b). -/
structure RepFacts where
  /-- RSRP of the downlink pathloss reference. -/
  rsrp : Int := 0
  /-- The BWP is configured with sets with and without `msg3-Repetitions`,
  or only with sets with it. -/
  msg3Both : Bool := false
  msg3Only : Bool := false
  rsrpThresholdMsg3 : Option Int := none
  /-- Contention-free resources were provided in the (Enhanced) LTM Cell
  Switch Command MAC CE and the repetition number it indicates (0: none). -/
  ltmCeCfra : Bool := false
  ltmCeRepNum : Nat := 0
  /-- Contention-free resources were provided and `rach-ConfigDedicated`
  indicates a Msg1 repetition number. -/
  cfraProvided : Bool := false
  dedicatedRepNum : Option Nat := none
  /-- For the selected RO type, the BWP is configured with sets with and
  without `msg1-Repetitions`, or only with sets with it; the Msg1 repetition
  numbers of its sets. -/
  msg1Mixed : Bool := false
  msg1Only : Bool := false
  bwpRepNumbers : List Nat := []
  sbfdSingle : Bool := false
  sbfdDual : Bool := false
  rsrpThr : RepThr := {}
  sbfdThr : RepThr := {}
  /-- Msg1 repetition for SI request: `si-RequestResourcesRepetitionNum2/4/8`
  configured, and the SI request resources are provided. -/
  siRep2 : Bool := false
  siRep4 : Bool := false
  siRep8 : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- Facts for the selection of the set of Random Access resources
(clauses 5.1.1b to 5.1.1d). -/
structure SetSelFacts where
  rep : RepFacts := {}
  eRedCapApplicable : Bool := false
  redCapApplicable : Bool := false
  /-- SDT is applicable (clause 5.27) and not for MT-SDT. -/
  sdtApplicable : Bool := false
  /-- `NSAG-ID`s for which the procedure is triggered. -/
  nsagIds : List Nat := []
  /-- `featurePriorities`, highest priority first. -/
  featurePriorities : List RaFeature := []
  /-- Set associated with the `additionalPCI` of the active TCI states, and the
  set configured in `EarlyUL-SyncConfig` for the carrier and cell of the
  PDCCH order for an LTM candidate cell (identities of the sets). -/
  additionalPciSet : Option Nat := none
  earlyUlSyncSet : Option Nat := none
  /-- `SSB-MTC-AdditionalPCI` is configured. -/
  additionalPciConfigured : Bool := false
  /-- Random Access resources for SI request with Msg1 repetition and its
  number were provided (clause 5.1.1b), and the selected BWP is
  `initialUplinkBWP-RedCap`. -/
  siRepNum : Option Nat := none
  redCapInitialUlBwp : Bool := false
  /-- Contention-free resources provided by the BeamFailureRecoveryConfig. -/
  bfrCfra : Bool := false
  deriving Repr, Inhabited

/-- A PUSCH occasion of MSGA: the slot of the PRACH occasion it corresponds to
and its index in the configuration. -/
structure PuschOcc where
  prachSlot : Nat := 0
  index : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- Facts for the PUSCH occasion of MSGA (clause 5.1.2a). -/
structure MsgAPuschFacts where
  /-- `msgA-CFRA-PUSCH` occasions and `msgA-PUSCH-Resource-Index` of the
  selected SSB. -/
  cfraOccasions : List PuschOcc := []
  cfraResourceIndex : Option Nat := none
  /-- Mapping of (preamble, PRACH slot) to a valid PUSCH occasion
  (clause 8.1A of TS 38.213). -/
  cbMapping : List (Nat × Nat × PuschOcc) := []
  /-- `msgA-PUSCH-ResourceGroupA` and `msgA-PUSCH-ResourceGroupB` (the index of
  the PUSCH configuration). -/
  groupA : Option Nat := none
  groupB : Option Nat := none
  deriving Repr, Inhabited

/-! ## Configuration -/

/-- One `ra-Prioritization`-like entry: `powerRampingStepHighPriority` and
`scalingFactorBI` (in percent, 100 = 1). -/
structure RaPrio where
  step : Option Int := none
  scalingFactorBI : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

/-- The prioritization entries that apply to the current procedure, after the
conditions of clause 5.1.1a on the selected carrier and on what upper layers
provide (NSAG-ID, Access Identity 1 or 2 with the matching
`ra-PrioritizationForAI` bit) have been evaluated. `none` means "not
configured or condition not met". -/
structure RaPrioSources where
  /-- `ra-Prioritization` in `beamFailureRecoveryConfig`. -/
  bfr : Option RaPrio := none
  /-- `ra-Prioritization` in `rach-ConfigDedicated`. -/
  dedicated : Option RaPrio := none
  /-- `ra-PrioritizationForSlicing` for the NSAG-ID given by upper layers. -/
  slicing : Option RaPrio := none
  /-- `ra-PrioritizationForAccessIdentity`, Access Identity 1 or 2 with its
  `ra-PrioritizationForAI` bit set. -/
  accessIdentity : Option RaPrio := none
  /-- `enableRA-PrioritizationForSlicing`. -/
  enableSlicing : Bool := false
  deriving Repr, Inhabited

/-- The prioritization entry selected by the precedence of clause 5.1.1a:
beam failure recovery, then dedicated (reconfiguration with sync or SCG
activation), then slicing and Access Identity together (the flag
`enableRA-PrioritizationForSlicing` decides), then slicing alone, then Access
Identity alone. -/
def RaPrioSources.resolve (src : RaPrioSources) (bfrInitiated dedicatedInitiated : Bool) :
    RaPrio :=
  if bfrInitiated && src.bfr.isSome then src.bfr.getD {}
  else if dedicatedInitiated && src.dedicated.isSome then src.dedicated.getD {}
  else match src.slicing, src.accessIdentity with
    | some sl, some ai => if src.enableSlicing then sl else ai
    | some sl, none => sl
    | none, some ai => ai
    | none, none => {}

/-- RRC configuration of the Random Access procedure for the selected set of
Random Access resources (clause 5.1.1). -/
structure RaConfig where
  /-- `preambleTransMax` of `RACH-ConfigGeneric`. -/
  preambleTransMax : Nat := 7
  /-- `preambleTransMax` of `RACH-ConfigGenericTwoStepRA`. -/
  preambleTransMaxTwoStep : Nat := 7
  /-- `msgA-TransMax` included in `RACH-ConfigCommonTwoStepRA`, when both RA
  types are configured. -/
  msgATransMax : Option Nat := none
  /-- `cfra-TwoStep` is configured for the selected carrier, with its own
  `msgA-TransMax` if any (clause 5.1.1a). -/
  cfraTwoStep : Option (Option Nat) := none
  /-- `preambleTransMaxRO-Type` and `preambleTransMax-Msg1-Repetition`, when
  applied (clauses 5.1.4 and 5.1.5). -/
  preambleTransMaxRoType : Option Nat := none
  preambleTransMaxMsg1Repetition : Option Nat := none
  /-- After a fallbackRAR the MAC entity may stop `msgB-ResponseWindow`
  (clause 5.1.4a, "may"): true stops it, false leaves it running (it has no
  effect on the outcome). -/
  stopMsgBWindowOnFallback : Bool := true
  /-- `sbfd-RACH-DualConfig` is configured for the procedure. -/
  sbfdDualConfigured : Bool := false
  /-- The sets of Random Access resources configured in the BWP and the
  values that each of them overrides. -/
  sets : List RaSet := []
  setParams : List (Nat × RaSetParams) := []
  powerRampingStep : Int := 2
  msgAPowerRampingStep : Int := 2
  preambleReceivedTargetPower : Int := -100
  msgAPreambleReceivedTargetPower : Int := -100
  /-- `sbfd-RACH-SingleConfig` is configured (with its own target power, if any). -/
  sbfdSingle : Option (Option Int) := none
  /-- `sbfd-RACH-DualConfig` is configured, with its `preambleReceivedTargetPower`. -/
  sbfdDual : Option Int := none
  /-- `beamFailureRecoveryConfig` of the active UL BWP: `powerRampingStep`,
  `preambleReceivedTargetPower` and `preambleTransMax`. -/
  bfrParams : Option (Int × Int × Nat) := none
  /-- Prioritization entries for 4-step and for 2-step RA. -/
  prio4 : RaPrioSources := {}
  prio2 : RaPrioSources := {}
  /-- `ra-Msg3SizeGroupA`, `messagePowerOffsetGroupB`, `msg3-DeltaPreamble`. -/
  raMsg3SizeGroupA : Nat := 56
  messagePowerOffsetGroupB4 : Int := 0
  msg3DeltaPreamble : Int := 0
  /-- Same for 2-step RA: `ra-MsgA-SizeGroupA`, `messagePowerOffsetGroupB`,
  `msgA-DeltaPreamble`. -/
  raMsgASizeGroupA : Nat := 56
  messagePowerOffsetGroupB2 : Int := 0
  msgADeltaPreamble : Int := 0
  groupB4Configured : Bool := false
  groupB2Configured : Bool := false
  /-- Timer values in ms (one tick is 1 ms). -/
  raResponseWindow : Nat := 10
  raResponseWindowBfr : Nat := 10
  /-- `ra-ResponseWindow` of `RACH-ConfigSIB1` (SIB1 request, clause 5.1.4). -/
  raResponseWindowSib1 : Nat := 10
  msgBResponseWindow : Nat := 10
  raContentionResolutionTimer : Nat := 64
  /-- `beamFailureRecoveryTimer` (none when not configured). -/
  beamFailureRecoveryTimer : Option Nat := none
  /-- `lbt-FailureRecoveryConfig` configured. -/
  lbtFailureRecovery : Bool := false
  /-- `spCell-BFR-CBRA` is configured with value true. -/
  spCellBfrCbra : Bool := false
  /-- DELTA_PREAMBLE of the selected preamble format (clause 7.3), in dB. -/
  deltaPreamble : Int := 0
  /-- The preamble format in use; when given, `DELTA_PREAMBLE` is the value of clause 7.3 for it,
  else `deltaPreamble`. -/
  preambleFormat : Option PreambleFormat := none
  /-- NOTE 1 of clause 5.1: when a new procedure is triggered while another is
  ongoing, it is up to the implementation to continue the ongoing one (false)
  or to start the new one (true). -/
  preferNewProcedure : Bool := false
  deriving Repr, Inhabited

/-! ## Variables of the procedure -/

/-- The UE variables of clause 5.1 and the parameters derived from the type of
Random Access. -/
structure RaVars where
  preambleIndex : Nat := 0
  preambleTransmissionCounter : Nat := 1
  powerRampingCounter : Nat := 1
  powerRampingStep : Int := 0
  receivedTargetPower : Int := 0
  /-- PREAMBLE_BACKOFF in 0.01 ms. -/
  backoff : Nat := 0
  pcmax : Int := 0
  /-- SCALING_FACTOR_BI in percent. -/
  scalingFactorBi : Nat := 100
  tempCRnti : Option Nat := none
  raType : RaType := .fourStep
  powerOffset2Step : Int := 0
  msgAPowerRampingStep : Int := 0
  roType : RoType := .first
  powerOffsetRoType : Int := 0
  previousRoTypePowerRampingStep : Int := 0
  /-- `preambleReceivedTargetPower` of `beamFailureRecoveryConfig`, when it is applied. -/
  bfrTargetPower : Option Int := none
  /-- `preambleTransMax` in force. -/
  transMax : Nat := 7
  /-- `msgA-TransMax` in force (clause 5.1.1a). -/
  msgATransMaxApplied : Option Nat := none
  carrier : RaCarrier := .nul
  /-- The selected set of Random Access resources (clause 5.1.1b), the
  partition parameters initialized from it, and the Msg1 repetition decision. -/
  setId : Option Nat := none
  partition : RaPartition := {}
  msg1Rep : Msg1Rep := {}
  deriving Repr, DecidableEq, Inhabited

/-- The configuration in force for the selected set of Random Access
resources: the values the set overrides replace the common ones (clause 5.1.1,
"according to the values configured by RRC for the selected set"). -/
def RaConfig.forSet (cfg : RaConfig) (id : Option Nat) : RaConfig :=
  match id with
  | none => cfg
  | some i =>
    match cfg.setParams.lookup i with
    | none => cfg
    | some p =>
      { cfg with
        powerRampingStep := p.powerRampingStep.getD cfg.powerRampingStep
        msgAPowerRampingStep := p.msgAPowerRampingStep.getD cfg.msgAPowerRampingStep
        preambleReceivedTargetPower :=
          p.preambleReceivedTargetPower.getD cfg.preambleReceivedTargetPower
        msgAPreambleReceivedTargetPower :=
          p.msgAPreambleReceivedTargetPower.getD cfg.msgAPreambleReceivedTargetPower
        preambleTransMax := p.preambleTransMax.getD cfg.preambleTransMax }

/-- Facts known when a Random Access procedure is initiated (clause 5.1.1). -/
structure RaInitFacts where
  /-- The carrier is explicitly signalled. -/
  signalledCarrier : Option RaCarrier := none
  /-- The Serving Cell is configured with supplementary uplink. -/
  sulConfigured : Bool := false
  /-- The RSRP of the DL pathloss reference is below `rsrp-ThresholdSSB-SUL`. -/
  rsrpBelowSulThreshold : Bool := false
  pcmaxNul : Int := 23
  pcmaxSul : Int := 23
  /-- The RACH occasion indicator of the PDCCH order is set to 1. -/
  rachOccasionIndicator : Bool := false
  /-- Contention-free Random Access Resources for beam failure recovery
  (4-step) provided for the selected BWP. -/
  bfrCfra4 : Bool := false
  /-- Contention-free resources for reconfiguration with sync (not LTM
  recovery), 4-step and 2-step, in `rach-ConfigDedicated`. -/
  reconfCfra4 : Bool := false
  reconfCfra2 : Bool := false
  /-- The reconfiguration with sync was initiated for recovery using an LTM candidate
  configuration (TS 38.331 clause 5.3.7.3). -/
  ltmRecovery : Bool := false
  /-- The LTM candidate cell of the PDCCH order is the one of the last preamble transmission. -/
  sameLtmCell : Bool := false
  /-- `ra-OccasionType` is `sbfd` for the procedure. -/
  occasionTypeSbfd : Bool := false
  /-- Random Access Resources for SI request / SIB1 request provided by RRC. -/
  siResources : Bool := false
  sib1Resources : Bool := false
  /-- `sbfd-RACH-SingleConfig` or `sbfd-RACH-DualConfig` configured. -/
  sbfdConfigured : Bool := false
  /-- `sbfd-RO-Type`: `none` not configured; `some true` is `sbfd`. -/
  sbfdRoType : Option Bool := none
  /-- `sbfd-RSRP-ThresholdRO-Type` and its usage: `some below` when
  configured (`true` is `below`). -/
  sbfdThresholdUsageBelow : Option Bool := none
  rsrpBelowSbfdThreshold : Bool := false
  rsrpAboveSbfdThreshold : Bool := false
  /-- Implementation choice of the initial RO type when nothing is configured
  (NOTE 5 of clause 5.1.1). -/
  implRoType : RoType := .first
  /-- The BWP is configured with both 2-step and 4-step resources, or with
  2-step resources only (within the selected set). -/
  bwpBoth : Bool := false
  bwpOnly2Step : Bool := false
  /-- RSRP of the DL pathloss reference above `msgA-RSRP-Threshold`. -/
  rsrpAboveMsgAThreshold : Bool := false
  /-- At least one Serving Cell of the MAC entity has two BFD-RS sets. -/
  anyCellTwoBfdSets : Bool := false
  /-- The uplink carrier of the Random Access has no `pusch-Config` (an SCell). -/
  uplinkWithoutPusch : Bool := false
  /-- Contention-free resources were provided in the (Enhanced) LTM Cell
  Switch Command MAC CE, and its RO field is set to 1. -/
  ltmCeCfra : Bool := false
  ltmCeRoField : Bool := false
  /-- The PDCCH order has the PRACH association indicator set to 1. -/
  prachAssociationIndicator : Bool := false
  /-- Facts for the selection of the set of Random Access resources. -/
  setSel : SetSelFacts := {}
  deriving Repr, Inhabited

/-! ## Initialization (clause 5.1.1) -/

/-- Select the explicitly signalled carrier and its PCMAX (5.1.1). -/
def selectSignalledCarrier (c : RaCarrier) (f : RaInitFacts) : RaCarrier × Int :=
  (c, match c with | .nul => f.pcmaxNul | .sul => f.pcmaxSul)

/-- Select the SUL carrier and its PCMAX (5.1.1). -/
def selectSulCarrier (f : RaInitFacts) : RaCarrier × Int :=
  (.sul, f.pcmaxSul)

/-- Select the NUL carrier and its PCMAX (5.1.1). -/
def selectNulCarrier (f : RaInitFacts) : RaCarrier × Int :=
  (.nul, f.pcmaxNul)

/-- Carrier selection and PCMAX (clause 5.1.1): the signalled carrier if any,
else SUL when supplementary uplink is configured and the pathloss reference
RSRP is below `rsrp-ThresholdSSB-SUL`, else NUL. -/
@[req "REQ-38321-5.1.1-015" "REQ-38321-5.1.1-016" "REQ-38321-5.1.1-017" "REQ-38321-5.1.1-018"]
def selectCarrier (f : RaInitFacts) : RaCarrier × Int :=
  match f.signalledCarrier with
  | some c => selectSignalledCarrier c f
  | none =>
    if f.sulConfigured && f.rsrpBelowSulThreshold then selectSulCarrier f
    else selectNulCarrier f

/-- With no signalled carrier, and unless supplementary uplink is configured and
the pathloss reference RSRP is below `rsrp-ThresholdSSB-SUL`, the NUL carrier
and its PCMAX are selected (clause 5.1.1). -/
@[req "REQ-38321-5.1.1-019" "REQ-38321-5.1.1-020"]
theorem selectCarrier_nul (f : RaInitFacts) (hs : f.signalledCarrier = none)
    (hc : (f.sulConfigured && f.rsrpBelowSulThreshold) = false) :
    selectCarrier f = (.nul, f.pcmaxNul) := by
  simp [selectCarrier, hs, hc, selectNulCarrier]

/-- RO_TYPE at initiation (clause 5.1.1). The second PRACH occasions are used
for contention-free resources flagged `sbfd` (or a PDCCH order with the RACH
occasion indicator set); otherwise, with SBFD configured and no
contention-free or SI resources, by `sbfd-RO-Type`, by the RSRP threshold, or
by an implementation choice; else the first occasions. -/
def initialRoType (trig : RaTrigger) (f : RaInitFacts) : RoType :=
  let pdcchNonZero := match trig with | .pdcchOrder i => i ≠ 0 | _ => false
  let cfraProvided :=
    pdcchNonZero || f.bfrCfra4 || f.reconfCfra4 || f.reconfCfra2 || f.siResources ||
      f.ltmCeCfra
  if (pdcchNonZero && f.rachOccasionIndicator) ||
     (trig.isBfr && f.bfrCfra4 && f.occasionTypeSbfd) ||
     (trig.isReconfWithSync && f.reconfCfra4 && f.occasionTypeSbfd) ||
     (f.ltmCeCfra && f.ltmCeRoField) then .second
  else if !cfraProvided && f.sbfdConfigured then
    match f.sbfdRoType with
    | some true => .second
    | some false => .first
    | none =>
      match f.sbfdThresholdUsageBelow with
      | some below =>
        if (f.rsrpBelowSbfdThreshold && below) || (f.rsrpAboveSbfdThreshold && !below) then .second
        else .first
      | none => f.implRoType
  else .first

/-- RA_TYPE at initiation (clause 5.1.1): 4-step when contention-free 4-step
resources are provided (PDCCH order with a non-zero index, SI request or SIB1
request resources, beam failure recovery, reconfiguration with sync) or the
second RO type is used; 2-step when the BWP offers both types and the RSRP is
above `msgA-RSRP-Threshold`, offers only 2-step, or contention-free 2-step
resources are provided; else 4-step. -/
def initialRaType (trig : RaTrigger) (ro : RoType) (f : RaInitFacts) : RaType :=
  let pdcchNonZero := match trig with | .pdcchOrder i => i ≠ 0 | _ => false
  if pdcchNonZero || (trig == .siRequest && f.siResources) ||
     (trig.isBfr && f.bfrCfra4) || (trig.isReconfWithSync && f.reconfCfra4) ||
     ro == .second || (trig == .sib1Request && f.sib1Resources) || f.ltmCeCfra then .fourStep
  else if (f.bwpBoth && f.rsrpAboveMsgAThreshold) || f.bwpOnly2Step ||
          (trig.isReconfWithSync && f.reconfCfra2) then .twoStep
  else .fourStep

/-- Apply a `RaPrio` entry's high-priority ramping step and BI scaling factor. -/
def applyRaPrio (v : RaVars) (p : RaPrio) : RaVars :=
  { v with
    powerRampingStep := p.step.getD v.powerRampingStep
    scalingFactorBi := p.scalingFactorBI.getD 100 }

/-- Baseline 2-step RA type parameters (clause 5.1.1a). -/
def initTwoStepBase (cfg : RaConfig) (v : RaVars) : RaVars :=
  { v with
    powerRampingStep := cfg.msgAPowerRampingStep
    scalingFactorBi := 100
    transMax := cfg.preambleTransMaxTwoStep }

/-- Apply `msgA-TransMax` from `cfra-TwoStep` (for dedicated initiation) or from
`RACH-ConfigCommonTwoStepRA` (clause 5.1.1a). -/
def initTwoStepMsgATransMax (cfg : RaConfig) (dedInit : Bool) : Option Nat :=
  match cfg.cfraTwoStep with
  | some own => if dedInit then own else cfg.msgATransMax
  | none => cfg.msgATransMax

/-- 2-step prioritization from `beamFailureRecoveryConfig` (clause 5.1.1a). -/
def prio2Bfr (v : RaVars) (bfrInit : Bool) (p : Option RaPrio) : Option RaVars :=
  if bfrInit then p.map (applyRaPrio v) else none

/-- 2-step prioritization from `rach-ConfigDedicated` (clause 5.1.1a). -/
def prio2Dedicated (v : RaVars) (dedInit : Bool) (p : Option RaPrio) : Option RaVars :=
  if dedInit then p.map (applyRaPrio v) else none

/-- 2-step prioritization when slicing and Access Identity apply and slicing is enabled. -/
def prio2BothSlicing (v : RaVars) (enableSlicing : Bool) (sl : RaPrio) : Option RaVars :=
  if enableSlicing then some (applyRaPrio v sl) else none

/-- 2-step prioritization when slicing and Access Identity apply and slicing is disabled. -/
def prio2BothAi (v : RaVars) (enableSlicing : Bool) (ai : RaPrio) : Option RaVars :=
  if !enableSlicing then some (applyRaPrio v ai) else none

/-- 2-step prioritization when only slicing applies (clause 5.1.1a). -/
def prio2SlicingOnly (v : RaVars) (sl : Option RaPrio) : Option RaVars :=
  sl.map (applyRaPrio v)

/-- 2-step prioritization when only Access Identity applies (clause 5.1.1a). -/
def prio2AiOnly (v : RaVars) (ai : Option RaPrio) : Option RaVars :=
  ai.map (applyRaPrio v)

/-- Apply 2-step RA prioritization according to clause 5.1.1a precedence. -/
def applyPrio2 (src : RaPrioSources) (v : RaVars) (bfrInitiated dedicatedInitiated : Bool) : RaVars :=
  match prio2Bfr v bfrInitiated src.bfr with
  | some v' => v'
  | none =>
    match prio2Dedicated v dedicatedInitiated src.dedicated with
    | some v' => v'
    | none =>
      match src.slicing, src.accessIdentity with
      | some sl, some ai =>
        ((prio2BothSlicing v src.enableSlicing sl).orElse
          fun _ => prio2BothAi v src.enableSlicing ai).getD v
      | some _, none => (prio2SlicingOnly v src.slicing).getD v
      | none, some _ => (prio2AiOnly v src.accessIdentity).getD v
      | none, none => applyRaPrio v {}

/-- Store the resolved 2-step power ramping step in `MSGA_PREAMBLE_POWER_RAMPING_STEP`. -/
def finalizeTwoStepVars (cfg : RaConfig) (v : RaVars) (dedInit : Bool) : RaVars :=
  { v with
    msgATransMaxApplied := initTwoStepMsgATransMax cfg dedInit
    msgAPowerRampingStep := v.powerRampingStep }

/-- Baseline 4-step RA type parameters (clause 5.1.1a). -/
def initFourStepBase (cfg : RaConfig) (v : RaVars) : RaVars :=
  { v with
    powerRampingStep := cfg.powerRampingStep
    scalingFactorBi := 100
    bfrTargetPower := none
    transMax := cfg.preambleTransMax }

/-- Apply `powerRampingStep`, `preambleReceivedTargetPower` and `preambleTransMax` of
`beamFailureRecoveryConfig` for SpCell beam failure recovery when it is configured for the active
UL BWP (clause 5.1.1a). -/
def initFourStepBfr (cfg : RaConfig) (v : RaVars) (trig : RaTrigger) (bfrCfgOnBwp : Bool) : RaVars :=
  match trig, bfrCfgOnBwp, cfg.bfrParams with
  | .spCellBfr, true, some (st, p, tm) =>
    { v with powerRampingStep := st, transMax := tm, bfrTargetPower := some p }
  | _, _, _ => v

/-- 4-step prioritization from `beamFailureRecoveryConfig` (clause 5.1.1a). -/
def prio4Bfr (v : RaVars) (bfrInit : Bool) (p : Option RaPrio) : Option RaVars :=
  if bfrInit then p.map (applyRaPrio v) else none

/-- 4-step prioritization from `rach-ConfigDedicated` (clause 5.1.1a). -/
def prio4Dedicated (v : RaVars) (dedInit : Bool) (p : Option RaPrio) : Option RaVars :=
  if dedInit then p.map (applyRaPrio v) else none

/-- 4-step prioritization when slicing and Access Identity apply and slicing is enabled. -/
def prio4BothSlicing (v : RaVars) (enableSlicing : Bool) (sl : RaPrio) : Option RaVars :=
  if enableSlicing then some (applyRaPrio v sl) else none

/-- 4-step prioritization when slicing and Access Identity apply and slicing is disabled. -/
def prio4BothAi (v : RaVars) (enableSlicing : Bool) (ai : RaPrio) : Option RaVars :=
  if !enableSlicing then some (applyRaPrio v ai) else none

/-- 4-step prioritization when only slicing applies (clause 5.1.1a). -/
def prio4SlicingOnly (v : RaVars) (sl : Option RaPrio) : Option RaVars :=
  sl.map (applyRaPrio v)

/-- 4-step prioritization when only Access Identity applies (clause 5.1.1a). -/
def prio4AiOnly (v : RaVars) (ai : Option RaPrio) : Option RaVars :=
  ai.map (applyRaPrio v)

/-- Apply 4-step RA prioritization according to clause 5.1.1a precedence. -/
def applyPrio4 (src : RaPrioSources) (v : RaVars) (bfrInitiated dedicatedInitiated : Bool) : RaVars :=
  match prio4Bfr v bfrInitiated src.bfr with
  | some v' => v'
  | none =>
    match prio4Dedicated v dedicatedInitiated src.dedicated with
    | some v' => v'
    | none =>
      match src.slicing, src.accessIdentity with
      | some sl, some ai =>
        ((prio4BothSlicing v src.enableSlicing sl).orElse
          fun _ => prio4BothAi v src.enableSlicing ai).getD v
      | some _, none => (prio4SlicingOnly v src.slicing).getD v
      | none, some _ => (prio4AiOnly v src.accessIdentity).getD v
      | none, none => applyRaPrio v {}

/-- `POWER_OFFSET_2STEP_RA` computed when switching from 2-step to 4-step RA (clause 5.1.1a). -/
def powerOffset2StepOnSwitch (rampCounter : Nat) (msgAStep fourStep : Int) : Int :=
  ((rampCounter : Int) - 1) * (msgAStep - fourStep)

/-- Variables specific to the Random Access type (clause 5.1.1a), at
initiation (`switched = false`) or after the type was switched from 2-step to
4-step. `bfrCfgOnBwp`: `beamFailureRecoveryConfig` is configured on the active
UL BWP (its prioritization applies for SpCell beam failure recovery in 2-step
RA and for any beam failure recovery in 4-step RA); `dedInit`:
initiated for reconfiguration with sync or SCG activation. -/
@[req "REQ-38321-5.1.1-040" "REQ-38321-5.1.1-041" "REQ-38321-5.1.1-042" "REQ-38321-5.1.1-057"]
def initTypeVars (cfg : RaConfig) (v : RaVars) (trig : RaTrigger) (switched : Bool)
    (bfrCfgOnBwp : Bool) (dedInit : Bool) : RaVars :=
  match v.raType with
  | .twoStep =>
    let v1 := applyPrio2 cfg.prio2 (initTwoStepBase cfg v)
      (trig == .spCellBfr && bfrCfgOnBwp) dedInit
    finalizeTwoStepVars cfg v1 dedInit
  | .fourStep =>
    let base := initFourStepBfr cfg (initFourStepBase cfg v) trig bfrCfgOnBwp
    let base := applyPrio4 cfg.prio4 base (trig.isBfr && bfrCfgOnBwp) dedInit
    if switched then
      { base with powerOffset2Step :=
          powerOffset2StepOnSwitch v.powerRampingCounter v.msgAPowerRampingStep base.powerRampingStep }
    else base

private theorem prio2Bfr_none (v : RaVars) (b : Bool) (p : Option RaPrio)
    (h : (b && p.isSome) = false) : prio2Bfr v b p = none := by
  cases b <;> cases p <;> simp_all [prio2Bfr]

private theorem prio2Dedicated_none (v : RaVars) (b : Bool) (p : Option RaPrio)
    (h : (b && p.isSome) = false) : prio2Dedicated v b p = none := by
  cases b <;> cases p <;> simp_all [prio2Dedicated]

private theorem prio4Bfr_none (v : RaVars) (b : Bool) (p : Option RaPrio)
    (h : (b && p.isSome) = false) : prio4Bfr v b p = none := by
  cases b <;> cases p <;> simp_all [prio4Bfr]

private theorem prio4Dedicated_none (v : RaVars) (b : Bool) (p : Option RaPrio)
    (h : (b && p.isSome) = false) : prio4Dedicated v b p = none := by
  cases b <;> cases p <;> simp_all [prio4Dedicated]

/-- 2-step RA applies `preambleTransMax` of `RACH-ConfigGenericTwoStepRA`; before any
prioritization the ramping step is `msgA-PreamblePowerRampingStep` and
`SCALING_FACTOR_BI` is 1 (clause 5.1.1a). -/
@[req "REQ-38321-5.1.1-022" "REQ-38321-5.1.1-023" "REQ-38321-5.1.1-024"]
theorem initTypeVars_twoStep_base (cfg : RaConfig) (v : RaVars) (trig : RaTrigger)
    (sw bfrCfg ded : Bool) (ht : v.raType = .twoStep) :
    (initTypeVars cfg v trig sw bfrCfg ded).transMax = cfg.preambleTransMaxTwoStep ∧
      (cfg.prio2 = {} →
        (initTypeVars cfg v trig sw bfrCfg ded).powerRampingStep = cfg.msgAPowerRampingStep ∧
          (initTypeVars cfg v trig sw bfrCfg ded).scalingFactorBi = 100) := by
  constructor
  · simp only [initTypeVars, ht, finalizeTwoStepVars, applyPrio2, prio2Bfr, prio2Dedicated,
      prio2BothSlicing, prio2BothAi, prio2SlicingOnly, prio2AiOnly]
    cases cfg.prio2.bfr <;> cases cfg.prio2.dedicated <;> cases cfg.prio2.slicing <;>
      cases cfg.prio2.accessIdentity <;> cases cfg.prio2.enableSlicing <;>
      cases (trig == .spCellBfr && bfrCfg) <;> cases ded <;> rfl
  · intro hp
    simp [initTypeVars, ht, hp, finalizeTwoStepVars, applyPrio2, prio2Bfr, prio2Dedicated,
      applyRaPrio, initTwoStepBase]

/-- The `msgA-TransMax` applied by 2-step RA: the one of `cfra-TwoStep` for
reconfiguration with sync or SCG activation with `cfra-TwoStep` configured,
else the one of `RACH-ConfigCommonTwoStepRA` (clause 5.1.1a). -/
@[req "REQ-38321-5.1.1-025" "REQ-38321-5.1.1-026"]
theorem initTypeVars_twoStep_msgATransMax (cfg : RaConfig) (v : RaVars) (trig : RaTrigger)
    (sw bfrCfg ded : Bool) (ht : v.raType = .twoStep) :
    (∀ own, ded = true → cfg.cfraTwoStep = some own →
        (initTypeVars cfg v trig sw bfrCfg ded).msgATransMaxApplied = own) ∧
      (ded = false ∨ cfg.cfraTwoStep = none →
        (initTypeVars cfg v trig sw bfrCfg ded).msgATransMaxApplied = cfg.msgATransMax) := by
  have h : (initTypeVars cfg v trig sw bfrCfg ded).msgATransMaxApplied =
      initTwoStepMsgATransMax cfg ded := by
    simp only [initTypeVars, ht, finalizeTwoStepVars]
  refine ⟨fun own hd hc => ?_, fun hn => ?_⟩
  · subst hd
    rw [h]
    simp [initTwoStepMsgATransMax, hc]
  · rw [h]
    unfold initTwoStepMsgATransMax
    rcases hn with hd | hc
    · cases cfg.cfraTwoStep <;> simp [hd]
    · simp [hc]

/-- 2-step RA keeps the resolved ramping step in
`MSGA_PREAMBLE_POWER_RAMPING_STEP` (clause 5.1.1a). -/
@[req "REQ-38321-5.1.1-039"]
theorem initTypeVars_twoStep_msgAStep (cfg : RaConfig) (v : RaVars) (trig : RaTrigger)
    (sw bfrCfg ded : Bool) (ht : v.raType = .twoStep) :
    (initTypeVars cfg v trig sw bfrCfg ded).msgAPowerRampingStep =
      (initTypeVars cfg v trig sw bfrCfg ded).powerRampingStep := by
  simp only [initTypeVars, ht, finalizeTwoStepVars]

/-- 4-step RA for SpCell beam failure recovery with `beamFailureRecoveryConfig`
applies its `preambleTransMax` and target power, and its ramping step when no
prioritization applies (clause 5.1.1a). -/
@[req "REQ-38321-5.1.1-044"]
theorem initTypeVars_fourStep_bfr (cfg : RaConfig) (v : RaVars) (sw ded : Bool) (st p : Int)
    (tm : Nat) (ht : v.raType = .fourStep) (hb : cfg.bfrParams = some (st, p, tm)) :
    (initTypeVars cfg v .spCellBfr sw true ded).transMax = tm ∧
      (initTypeVars cfg v .spCellBfr sw true ded).bfrTargetPower = some p ∧
      (cfg.prio4 = {} → (initTypeVars cfg v .spCellBfr sw true ded).powerRampingStep = st) := by
  refine ⟨?_, ?_, fun hp => ?_⟩
  all_goals
    simp only [initTypeVars, ht, initFourStepBfr, hb, applyPrio4, prio4Bfr, prio4Dedicated,
      prio4BothSlicing, prio4BothAi, prio4SlicingOnly, prio4AiOnly]
  · cases cfg.prio4.bfr <;> cases cfg.prio4.dedicated <;> cases cfg.prio4.slicing <;>
      cases cfg.prio4.accessIdentity <;> cases cfg.prio4.enableSlicing <;> cases ded <;>
      cases sw <;> rfl
  · cases cfg.prio4.bfr <;> cases cfg.prio4.dedicated <;> cases cfg.prio4.slicing <;>
      cases cfg.prio4.accessIdentity <;> cases cfg.prio4.enableSlicing <;> cases ded <;>
      cases sw <;> rfl
  · cases sw <;> simp [hp, applyRaPrio]

/-- 2-step RA for SpCell beam failure recovery with `beamFailureRecoveryConfig` takes the ramping
step and backoff scaling of its prioritization, when configured (clause 5.1.1a). -/
@[req "REQ-38321-5.1.1-027" "REQ-38321-5.1.1-028"]
theorem initTypeVars_twoStep_bfrPrio (cfg : RaConfig) (v : RaVars) (trig : RaTrigger)
    (sw bfrCfg ded : Bool) (q : RaPrio)
    (ht : v.raType = .twoStep) (hb : (trig == .spCellBfr && bfrCfg) = true) (hp : cfg.prio2.bfr = some q) :
    (initTypeVars cfg v trig sw bfrCfg ded).powerRampingStep =
        q.step.getD cfg.msgAPowerRampingStep ∧
      (initTypeVars cfg v trig sw bfrCfg ded).scalingFactorBi = q.scalingFactorBI.getD 100 := by
  simp only [initTypeVars, ht, finalizeTwoStepVars, applyPrio2, prio2Bfr, hb, hp, ite_true, Option.map_some]
  exact ⟨rfl, rfl⟩

/-- Else 2-step RA for reconfiguration with sync or SCG activation takes the
prioritization of `rach-ConfigDedicated`, when configured (clause 5.1.1a). -/
@[req "REQ-38321-5.1.1-029" "REQ-38321-5.1.1-030"]
theorem initTypeVars_twoStep_dedicatedPrio (cfg : RaConfig) (v : RaVars) (trig : RaTrigger)
    (sw bfrCfg ded : Bool) (q : RaPrio)
    (ht : v.raType = .twoStep) (hb : ((trig == .spCellBfr && bfrCfg) && cfg.prio2.bfr.isSome) = false) (hded : ded = true)
    (hp : cfg.prio2.dedicated = some q) :
    (initTypeVars cfg v trig sw bfrCfg ded).powerRampingStep =
        q.step.getD cfg.msgAPowerRampingStep ∧
      (initTypeVars cfg v trig sw bfrCfg ded).scalingFactorBi = q.scalingFactorBI.getD 100 := by
  simp only [initTypeVars, ht, finalizeTwoStepVars, applyPrio2, prio2Bfr_none _ _ _ hb, prio2Dedicated, hded, hp, ite_true,
    Option.map_some]
  exact ⟨rfl, rfl⟩

/-- Else, with both slicing and Access Identity prioritization and
`enableRA-PrioritizationForSlicing` true, 2-step RA takes the slicing one (clause
5.1.1a). -/
@[req "REQ-38321-5.1.1-031" "REQ-38321-5.1.1-032"]
theorem initTypeVars_twoStep_bothSlicing (cfg : RaConfig) (v : RaVars) (trig : RaTrigger)
    (sw bfrCfg ded : Bool) (sl ai : RaPrio)
    (ht : v.raType = .twoStep) (hb : ((trig == .spCellBfr && bfrCfg) && cfg.prio2.bfr.isSome) = false)
    (hd : (ded && cfg.prio2.dedicated.isSome) = false) (hs : cfg.prio2.slicing = some sl)
    (ha : cfg.prio2.accessIdentity = some ai) (he : cfg.prio2.enableSlicing = true) :
    (initTypeVars cfg v trig sw bfrCfg ded).powerRampingStep =
        sl.step.getD cfg.msgAPowerRampingStep ∧
      (initTypeVars cfg v trig sw bfrCfg ded).scalingFactorBi = sl.scalingFactorBI.getD 100 := by
  simp only [initTypeVars, ht, finalizeTwoStepVars, applyPrio2, prio2Bfr_none _ _ _ hb, prio2Dedicated_none _ _ _ hd, hs, ha, he,
    prio2BothSlicing, prio2BothAi, Bool.not_true, Bool.false_eq_true, ite_true,
    ite_false, Option.orElse_some, Option.getD_some]
  exact ⟨rfl, rfl⟩

/-- Else, with both slicing and Access Identity prioritization and
`enableRA-PrioritizationForSlicing` false, 2-step RA takes the Access Identity one (clause
5.1.1a). -/
@[req "REQ-38321-5.1.1-033" "REQ-38321-5.1.1-034"]
theorem initTypeVars_twoStep_bothAi (cfg : RaConfig) (v : RaVars) (trig : RaTrigger)
    (sw bfrCfg ded : Bool) (sl ai : RaPrio)
    (ht : v.raType = .twoStep) (hb : ((trig == .spCellBfr && bfrCfg) && cfg.prio2.bfr.isSome) = false)
    (hd : (ded && cfg.prio2.dedicated.isSome) = false) (hs : cfg.prio2.slicing = some sl)
    (ha : cfg.prio2.accessIdentity = some ai) (he : cfg.prio2.enableSlicing = false) :
    (initTypeVars cfg v trig sw bfrCfg ded).powerRampingStep =
        ai.step.getD cfg.msgAPowerRampingStep ∧
      (initTypeVars cfg v trig sw bfrCfg ded).scalingFactorBi = ai.scalingFactorBI.getD 100 := by
  simp only [initTypeVars, ht, finalizeTwoStepVars, applyPrio2, prio2Bfr_none _ _ _ hb, prio2Dedicated_none _ _ _ hd, hs, ha, he,
    prio2BothSlicing, prio2BothAi, Bool.not_false, Bool.false_eq_true, ite_true,
    ite_false, Option.orElse_none, Option.getD_some]
  exact ⟨rfl, rfl⟩

/-- Else, with only slicing prioritization, 2-step RA takes it (clause 5.1.1a). -/
@[req "REQ-38321-5.1.1-035" "REQ-38321-5.1.1-036"]
theorem initTypeVars_twoStep_slicingPrio (cfg : RaConfig) (v : RaVars) (trig : RaTrigger)
    (sw bfrCfg ded : Bool) (q : RaPrio)
    (ht : v.raType = .twoStep) (hb : ((trig == .spCellBfr && bfrCfg) && cfg.prio2.bfr.isSome) = false)
    (hd : (ded && cfg.prio2.dedicated.isSome) = false) (hs : cfg.prio2.slicing = some q)
    (hn : cfg.prio2.accessIdentity = none) :
    (initTypeVars cfg v trig sw bfrCfg ded).powerRampingStep =
        q.step.getD cfg.msgAPowerRampingStep ∧
      (initTypeVars cfg v trig sw bfrCfg ded).scalingFactorBi = q.scalingFactorBI.getD 100 := by
  simp only [initTypeVars, ht, finalizeTwoStepVars, applyPrio2, prio2Bfr_none _ _ _ hb, prio2Dedicated_none _ _ _ hd, hs, hn,
    prio2SlicingOnly, Option.map_some, Option.getD_some]
  exact ⟨rfl, rfl⟩

/-- Else, with only Access Identity prioritization, 2-step RA takes it (clause 5.1.1a). -/
@[req "REQ-38321-5.1.1-037" "REQ-38321-5.1.1-038"]
theorem initTypeVars_twoStep_accessIdentityPrio (cfg : RaConfig) (v : RaVars) (trig : RaTrigger)
    (sw bfrCfg ded : Bool) (q : RaPrio)
    (ht : v.raType = .twoStep) (hb : ((trig == .spCellBfr && bfrCfg) && cfg.prio2.bfr.isSome) = false)
    (hd : (ded && cfg.prio2.dedicated.isSome) = false) (hs : cfg.prio2.accessIdentity = some q)
    (hn : cfg.prio2.slicing = none) :
    (initTypeVars cfg v trig sw bfrCfg ded).powerRampingStep =
        q.step.getD cfg.msgAPowerRampingStep ∧
      (initTypeVars cfg v trig sw bfrCfg ded).scalingFactorBi = q.scalingFactorBI.getD 100 := by
  simp only [initTypeVars, ht, finalizeTwoStepVars, applyPrio2, prio2Bfr_none _ _ _ hb, prio2Dedicated_none _ _ _ hd, hs, hn,
    prio2AiOnly, Option.map_some, Option.getD_some]
  exact ⟨rfl, rfl⟩

/-- 4-step RA for beam failure recovery with `beamFailureRecoveryConfig` takes the ramping
step and backoff scaling of its prioritization, when configured (clause 5.1.1a). -/
@[req "REQ-38321-5.1.1-045" "REQ-38321-5.1.1-046"]
theorem initTypeVars_fourStep_bfrPrio (cfg : RaConfig) (v : RaVars) (trig : RaTrigger)
    (sw bfrCfg ded : Bool) (q : RaPrio)
    (ht : v.raType = .fourStep) (hb : (trig.isBfr && bfrCfg) = true) (hp : cfg.prio4.bfr = some q) :
    (initTypeVars cfg v trig sw bfrCfg ded).powerRampingStep =
        q.step.getD (initFourStepBfr cfg (initFourStepBase cfg v) trig bfrCfg).powerRampingStep ∧
      (initTypeVars cfg v trig sw bfrCfg ded).scalingFactorBi = q.scalingFactorBI.getD 100 := by
  simp only [initTypeVars, ht, applyPrio4, prio4Bfr, hb, hp, ite_true, Option.map_some]
  cases sw <;> exact ⟨rfl, rfl⟩

/-- Else 4-step RA for reconfiguration with sync or SCG activation takes the
prioritization of `rach-ConfigDedicated`, when configured (clause 5.1.1a). -/
@[req "REQ-38321-5.1.1-047" "REQ-38321-5.1.1-048"]
theorem initTypeVars_fourStep_dedicatedPrio (cfg : RaConfig) (v : RaVars) (trig : RaTrigger)
    (sw bfrCfg ded : Bool) (q : RaPrio)
    (ht : v.raType = .fourStep) (hb : ((trig.isBfr && bfrCfg) && cfg.prio4.bfr.isSome) = false) (hded : ded = true)
    (hp : cfg.prio4.dedicated = some q) :
    (initTypeVars cfg v trig sw bfrCfg ded).powerRampingStep =
        q.step.getD (initFourStepBfr cfg (initFourStepBase cfg v) trig bfrCfg).powerRampingStep ∧
      (initTypeVars cfg v trig sw bfrCfg ded).scalingFactorBi = q.scalingFactorBI.getD 100 := by
  simp only [initTypeVars, ht, applyPrio4, prio4Bfr_none _ _ _ hb, prio4Dedicated, hded, hp, ite_true,
    Option.map_some]
  cases sw <;> exact ⟨rfl, rfl⟩

/-- Else, with both slicing and Access Identity prioritization and
`enableRA-PrioritizationForSlicing` true, 4-step RA takes the slicing one (clause
5.1.1a). -/
@[req "REQ-38321-5.1.1-049" "REQ-38321-5.1.1-050"]
theorem initTypeVars_fourStep_bothSlicing (cfg : RaConfig) (v : RaVars) (trig : RaTrigger)
    (sw bfrCfg ded : Bool) (sl ai : RaPrio)
    (ht : v.raType = .fourStep) (hb : ((trig.isBfr && bfrCfg) && cfg.prio4.bfr.isSome) = false)
    (hd : (ded && cfg.prio4.dedicated.isSome) = false) (hs : cfg.prio4.slicing = some sl)
    (ha : cfg.prio4.accessIdentity = some ai) (he : cfg.prio4.enableSlicing = true) :
    (initTypeVars cfg v trig sw bfrCfg ded).powerRampingStep =
        sl.step.getD (initFourStepBfr cfg (initFourStepBase cfg v) trig bfrCfg).powerRampingStep ∧
      (initTypeVars cfg v trig sw bfrCfg ded).scalingFactorBi = sl.scalingFactorBI.getD 100 := by
  simp only [initTypeVars, ht, applyPrio4, prio4Bfr_none _ _ _ hb, prio4Dedicated_none _ _ _ hd, hs, ha, he,
    prio4BothSlicing, prio4BothAi, Bool.not_true, Bool.false_eq_true, ite_true,
    ite_false, Option.orElse_some, Option.getD_some]
  cases sw <;> exact ⟨rfl, rfl⟩

/-- Else, with both slicing and Access Identity prioritization and
`enableRA-PrioritizationForSlicing` false, 4-step RA takes the Access Identity one (clause
5.1.1a). -/
@[req "REQ-38321-5.1.1-051" "REQ-38321-5.1.1-052"]
theorem initTypeVars_fourStep_bothAi (cfg : RaConfig) (v : RaVars) (trig : RaTrigger)
    (sw bfrCfg ded : Bool) (sl ai : RaPrio)
    (ht : v.raType = .fourStep) (hb : ((trig.isBfr && bfrCfg) && cfg.prio4.bfr.isSome) = false)
    (hd : (ded && cfg.prio4.dedicated.isSome) = false) (hs : cfg.prio4.slicing = some sl)
    (ha : cfg.prio4.accessIdentity = some ai) (he : cfg.prio4.enableSlicing = false) :
    (initTypeVars cfg v trig sw bfrCfg ded).powerRampingStep =
        ai.step.getD (initFourStepBfr cfg (initFourStepBase cfg v) trig bfrCfg).powerRampingStep ∧
      (initTypeVars cfg v trig sw bfrCfg ded).scalingFactorBi = ai.scalingFactorBI.getD 100 := by
  simp only [initTypeVars, ht, applyPrio4, prio4Bfr_none _ _ _ hb, prio4Dedicated_none _ _ _ hd, hs, ha, he,
    prio4BothSlicing, prio4BothAi, Bool.not_false, Bool.false_eq_true, ite_true,
    ite_false, Option.orElse_none, Option.getD_some]
  cases sw <;> exact ⟨rfl, rfl⟩

/-- Else, with only slicing prioritization, 4-step RA takes it (clause 5.1.1a). -/
@[req "REQ-38321-5.1.1-053" "REQ-38321-5.1.1-054"]
theorem initTypeVars_fourStep_slicingPrio (cfg : RaConfig) (v : RaVars) (trig : RaTrigger)
    (sw bfrCfg ded : Bool) (q : RaPrio)
    (ht : v.raType = .fourStep) (hb : ((trig.isBfr && bfrCfg) && cfg.prio4.bfr.isSome) = false)
    (hd : (ded && cfg.prio4.dedicated.isSome) = false) (hs : cfg.prio4.slicing = some q)
    (hn : cfg.prio4.accessIdentity = none) :
    (initTypeVars cfg v trig sw bfrCfg ded).powerRampingStep =
        q.step.getD (initFourStepBfr cfg (initFourStepBase cfg v) trig bfrCfg).powerRampingStep ∧
      (initTypeVars cfg v trig sw bfrCfg ded).scalingFactorBi = q.scalingFactorBI.getD 100 := by
  simp only [initTypeVars, ht, applyPrio4, prio4Bfr_none _ _ _ hb, prio4Dedicated_none _ _ _ hd, hs, hn,
    prio4SlicingOnly, Option.map_some, Option.getD_some]
  cases sw <;> exact ⟨rfl, rfl⟩

/-- Else, with only Access Identity prioritization, 4-step RA takes it (clause 5.1.1a). -/
@[req "REQ-38321-5.1.1-055" "REQ-38321-5.1.1-056"]
theorem initTypeVars_fourStep_accessIdentityPrio (cfg : RaConfig) (v : RaVars) (trig : RaTrigger)
    (sw bfrCfg ded : Bool) (q : RaPrio)
    (ht : v.raType = .fourStep) (hb : ((trig.isBfr && bfrCfg) && cfg.prio4.bfr.isSome) = false)
    (hd : (ded && cfg.prio4.dedicated.isSome) = false) (hs : cfg.prio4.accessIdentity = some q)
    (hn : cfg.prio4.slicing = none) :
    (initTypeVars cfg v trig sw bfrCfg ded).powerRampingStep =
        q.step.getD (initFourStepBfr cfg (initFourStepBase cfg v) trig bfrCfg).powerRampingStep ∧
      (initTypeVars cfg v trig sw bfrCfg ded).scalingFactorBi = q.scalingFactorBI.getD 100 := by
  simp only [initTypeVars, ht, applyPrio4, prio4Bfr_none _ _ _ hb, prio4Dedicated_none _ _ _ hd, hs, hn,
    prio4AiOnly, Option.map_some, Option.getD_some]
  cases sw <;> exact ⟨rfl, rfl⟩

/-- Initialize preamble transmission counter, power ramping counter and backoff (5.1.1). -/
def initRaCounters (v : RaVars) : RaVars :=
  { v with preambleTransmissionCounter := 1, powerRampingCounter := 1, backoff := 0 }

/-- Initialize `POWER_OFFSET_2STEP_RA` and `POWER_OFFSET_RO_TYPE` to 0 dB (5.1.1). -/
def initRaOffsets (v : RaVars) : RaVars :=
  { v with powerOffset2Step := 0, powerOffsetRoType := 0 }

/-- `PREAMBLE_POWER_RAMPING_COUNTER` at initiation: 1, except for a PDCCH order for an LTM
candidate cell that indicates a re-transmission to the cell of the last preamble transmission,
which keeps the previous counter (clause 5.1.1). -/
@[req "REQ-38321-5.1.1-011"]
def initRampingCounter (trig : RaTrigger) (sameLtmCell : Bool) (v : RaVars) : RaVars :=
  match trig with
  | .ltmCandidatePdcchOrder true _ =>
    if sameLtmCell then v else { v with powerRampingCounter := 1 }
  | _ => { v with powerRampingCounter := 1 }

/-- Variables set when the procedure is initiated (clause 5.1.1): transmission
counter 1, ramping counter 1, backoff 0, offsets 0, carrier and PCMAX, RO_TYPE,
RA_TYPE, then the variables of clause 5.1.1a. -/
def initVars (cfg : RaConfig) (trig : RaTrigger) (f : RaInitFacts) : RaVars :=
  let cp := selectCarrier f
  let ro := initialRoType trig f
  let ty := initialRaType trig ro f
  let v := initRaOffsets (initRaCounters { carrier := cp.1, pcmax := cp.2, roType := ro, raType := ty })
  initTypeVars cfg v trig false cfg.bfrParams.isSome
    (raDedicatedInit trig f.ltmRecovery)

/-- A Random Access procedure on an SCell or an LTM candidate cell is initiated only by a PDCCH
order with a `ra-PreambleIndex` different from `0b000000` (clause 5.1). -/
def scellInitiationAllowed (trig : RaTrigger) : Bool :=
  match trig with
  | .pdcchOrder i => i != 0
  | .ltmCandidatePdcchOrder _ i => i != 0
  | _ => false

/-- On an SCell, a PDCCH order with zero preamble index is rejected. -/
theorem scellInitiationAllowed_zero_false : scellInitiationAllowed (.pdcchOrder 0) = false := rfl

private theorem prio_opt_counters (v v' : RaVars) (b : Bool) (p : Option RaPrio)
    (h : (if b then p.map (applyRaPrio v) else none) = some v') :
    v'.preambleTransmissionCounter = v.preambleTransmissionCounter ∧
    v'.powerRampingCounter = v.powerRampingCounter ∧
    v'.backoff = v.backoff := by
  cases b <;> cases p <;> simp at h; subst h; exact ⟨rfl, rfl, rfl⟩

private theorem applyPrio2_counters (src : RaPrioSources) (v : RaVars) (b d : Bool) :
    (applyPrio2 src v b d).preambleTransmissionCounter = v.preambleTransmissionCounter ∧
    (applyPrio2 src v b d).powerRampingCounter = v.powerRampingCounter ∧
    (applyPrio2 src v b d).backoff = v.backoff := by
  unfold applyPrio2 prio2Bfr prio2Dedicated prio2BothSlicing prio2BothAi prio2SlicingOnly prio2AiOnly
  split
  · next h => exact prio_opt_counters v _ b src.bfr h
  · split
    · next h => exact prio_opt_counters v _ d src.dedicated h
    · split
      · cases src.enableSlicing <;> simp [applyRaPrio]
      · cases src.slicing <;> simp [applyRaPrio]
      · cases src.accessIdentity <;> simp [applyRaPrio]
      · simp [applyRaPrio]

private theorem applyPrio4_counters (src : RaPrioSources) (v : RaVars) (b d : Bool) :
    (applyPrio4 src v b d).preambleTransmissionCounter = v.preambleTransmissionCounter ∧
    (applyPrio4 src v b d).powerRampingCounter = v.powerRampingCounter ∧
    (applyPrio4 src v b d).backoff = v.backoff := by
  unfold applyPrio4 prio4Bfr prio4Dedicated prio4BothSlicing prio4BothAi prio4SlicingOnly prio4AiOnly
  split
  · next h => exact prio_opt_counters v _ b src.bfr h
  · split
    · next h => exact prio_opt_counters v _ d src.dedicated h
    · split
      · cases src.enableSlicing <;> simp [applyRaPrio]
      · cases src.slicing <;> simp [applyRaPrio]
      · cases src.accessIdentity <;> simp [applyRaPrio]
      · simp [applyRaPrio]

private theorem applyPrio2_offsets (src : RaPrioSources) (v : RaVars) (b d : Bool) :
    (applyPrio2 src v b d).powerOffset2Step = v.powerOffset2Step ∧
    (applyPrio2 src v b d).powerOffsetRoType = v.powerOffsetRoType := by
  unfold applyPrio2 prio2Bfr prio2Dedicated prio2BothSlicing prio2BothAi prio2SlicingOnly prio2AiOnly
  cases src.bfr <;> cases src.dedicated <;> cases src.slicing <;> cases src.accessIdentity <;>
    cases src.enableSlicing <;> cases b <;> cases d <;> simp [applyRaPrio]

private theorem applyPrio4_offsets (src : RaPrioSources) (v : RaVars) (b d : Bool) :
    (applyPrio4 src v b d).powerOffset2Step = v.powerOffset2Step ∧
    (applyPrio4 src v b d).powerOffsetRoType = v.powerOffsetRoType := by
  unfold applyPrio4 prio4Bfr prio4Dedicated prio4BothSlicing prio4BothAi prio4SlicingOnly prio4AiOnly
  cases src.bfr <;> cases src.dedicated <;> cases src.slicing <;> cases src.accessIdentity <;>
    cases src.enableSlicing <;> cases b <;> cases d <;> simp [applyRaPrio]

/-- At initiation, `PREAMBLE_TRANSMISSION_COUNTER` is 1 and `PREAMBLE_BACKOFF` is 0 ms
(clause 5.1.1). -/
@[req "REQ-38321-5.1.1-010" "REQ-38321-5.1.1-012"]
theorem initVars_counters (cfg : RaConfig) (trig : RaTrigger) (f : RaInitFacts) :
    (initVars cfg trig f).preambleTransmissionCounter = 1 ∧
    (initVars cfg trig f).powerRampingCounter = 1 ∧ (initVars cfg trig f).backoff = 0 := by
  unfold initVars initTypeVars initRaOffsets initRaCounters
  cases h : initialRaType trig (initialRoType trig f) f
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    have hc := applyPrio4_counters cfg.prio4
      (initFourStepBfr cfg (initFourStepBase cfg
        { carrier := (selectCarrier f).1, pcmax := (selectCarrier f).2,
          roType := initialRoType trig f, raType := .fourStep }) trig cfg.bfrParams.isSome)
      (trig.isBfr && cfg.bfrParams.isSome)
      (raDedicatedInit trig f.ltmRecovery)
    simp only [initFourStepBfr, initFourStepBase] at hc ⊢
    split at hc <;> exact hc
  · simp only [h, finalizeTwoStepVars]
    exact applyPrio2_counters _ _ _ _

/-- At initiation, `POWER_OFFSET_2STEP_RA` and `POWER_OFFSET_RO_TYPE` are 0 dB (clause 5.1.1). -/
@[req "REQ-38321-5.1.1-013" "REQ-38321-5.1.1-014"]
theorem initVars_offsets (cfg : RaConfig) (trig : RaTrigger) (f : RaInitFacts) :
    (initVars cfg trig f).powerOffset2Step = 0 ∧ (initVars cfg trig f).powerOffsetRoType = 0 := by
  unfold initVars initTypeVars initRaOffsets initRaCounters
  cases h : initialRaType trig (initialRoType trig f) f
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    have hc := applyPrio4_offsets cfg.prio4
      (initFourStepBfr cfg (initFourStepBase cfg
        { carrier := (selectCarrier f).1, pcmax := (selectCarrier f).2,
          roType := initialRoType trig f, raType := .fourStep }) trig cfg.bfrParams.isSome)
      (trig.isBfr && cfg.bfrParams.isSome)
      (raDedicatedInit trig f.ltmRecovery)
    simp only [initFourStepBfr, initFourStepBase] at hc ⊢
    split at hc <;> exact hc
  · simp only [h, finalizeTwoStepVars]
    exact applyPrio2_offsets _ _ _ _

/-! ## Resource selection (clauses 5.1.2 and 5.1.2a) -/

/-- A candidate beam reference signal. -/
inductive BeamRs where
  | ssb (id : Nat)
  | csiRs (id : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Environment facts available when the resource selection is performed:
measurements, configuration of resources, and the random choices. -/
structure RaSelFacts where
  /-- Beam failure recovery: the BFR timer is running or not configured, and
  contention-free resources for BFR are provided. -/
  bfrCfraAvailable : Bool := false
  /-- A candidate in `candidateBeamRSList` above its RSRP threshold (the one
  the implementation selects). -/
  bfrCandidate : Option BeamRs := none
  /-- The `ra-PreambleIndex`es configured for the SSBs and CSI-RSs of `candidateBeamRSList`. -/
  bfrPreambles : List (BeamRs × Nat) := []
  /-- The SSB of `candidateBeamRSList` quasi-colocated with the selected CSI-RS. -/
  qclSsb : Nat := 0
  /-- The SSB signalled by the PDCCH order. -/
  pdcchSsb : Nat := 0
  /-- Contention-free resources signalled by an LTM Cell Switch Command MAC CE:
  `(preamble index, ssb)` when the SSB's SS-RSRP is above `rsrp-ThresholdSSB`. -/
  ltmCfra : Option (Nat × Nat) := none
  /-- LTM Cell Switch Command provides contention-free resources, or the
  procedure was initiated for recovery with an LTM candidate configuration. -/
  ltmExcludesDedicated : Bool := false
  /-- Contention-free resources in `rach-ConfigDedicated` associated with SSBs
  and an SSB above `rsrp-ThresholdSSB` among them (the selected one). -/
  dedicatedSsb : Option Nat := none
  /-- Same for CSI-RSs above `rsrp-ThresholdCSI-RS`. -/
  dedicatedCsi : Option Nat := none
  /-- An SSB above the applicable threshold (`rsrp-ThresholdSSB`,
  `sib1-RSRP-ThresholdSSB` or `msgA-RSRP-ThresholdSSB`), if one is available. -/
  ssbAbove : Option Nat := none
  /-- The SSB to take when none is above the threshold ("select any SSB"). -/
  anySsb : Nat := 0
  /-- The `ra-PreambleIndex`es configured in `rach-ConfigDedicated` for the SSBs and CSI-RSs. -/
  dedicatedPreambles : List (BeamRs × Nat) := []
  /-- The contention-based preambles of the selected RA type associated with the selected SSB, in
  Random Access Preambles group A and group B. -/
  groupAPreambles : List Nat := []
  groupBPreambles : List Nat := []
  /-- A uniform random draw, which picks the contention-based preamble. -/
  preambleDraw : Nat := 0
  /-- The draw of an SI or SIB1 request preamble (`siPreamble`); without a preamble partition it
  is the preamble itself. -/
  preamble : Nat := 0
  /-- The type was switched from 2-step to 4-step during this procedure, and
  the group selected then (if any). -/
  switchedFrom2Step : Bool := false
  groupSelectedBefore : Option RaGroup := none
  /-- The MSGA payload TBS configured in `rach-ConfigDedicated` corresponds to
  group B. -/
  dedicatedMsgAIsGroupB : Bool := false
  /-- The Msg3 buffer is empty (first Msg3), else Msg3 is being retransmitted. -/
  msg3BufferEmpty : Bool := true
  /-- Group used for the first transmission of Msg3, for retransmissions. -/
  firstMsg3Group : RaGroup := .a
  /-- Potential Msg3 (or MSGA payload) size, pathloss, CCCH information. -/
  potentialSize : Nat := 0
  pathloss : Int := 0
  ccchInitiated : Bool := false
  ccchSduSizePlusSubheader : Nat := 0
  /-- Contention-free 2-step resources configured. -/
  cfra2Configured : Bool := false
  /-- Random Access Resources for SI request / SIB1 request have been provided
  by RRC (clause 5.1.2); filled from `RaInitFacts` by the procedure. -/
  siResources : Bool := false
  sib1Resources : Bool := false
  /-- The selected PRACH occasion. -/
  occasion : RaOccasion := {}
  /-- Random draw for the backoff (reduced by `randomBackoff`). -/
  backoffDraw : Nat := 0
  /-- The preamble or Msg3 is transmitted on a non-terrestrial network. -/
  ntn : Bool := false
  /-- The Msg3 transmission is scheduled with PUSCH repetition Type A. -/
  msg3PuschRepTypeA : Bool := false
  /-- A PDCCH addressed to the TC-RNTI with an uplink grant for a Msg3
  retransmission was received after the contention resolution timer started
  (NTN, clause 5.1.5). -/
  msg3RetxGrantReceived : Bool := false
  /-- The partition of preambles of the SI request or SIB1 request resources:
  `(ra-PreambleStartIndex or sib1-RA-PreambleStartIndex, preambles per SSB,
  rank of the selected SSB)` (clause 5.1.2). -/
  siPartition : Option (Nat × Nat × Nat) := none
  /-- UE-gNB round trip time in ms (NTN). -/
  ueGnbRtt : Nat := 0
  /-- The PDCCH order for an LTM candidate cell indicates the same LTM
  candidate cell and the same SSB as the last preamble transmission. -/
  sameLtmCellAndSsb : Bool := false
  /-- PUSCH occasions of MSGA. -/
  msgAPusch : MsgAPuschFacts := {}
  /-- The criteria to select contention-free resources are met during the
  backoff time (clauses 5.1.4, 5.1.4a, 5.1.5). -/
  cfraCriteriaMet : Bool := false
  deriving Repr, Inhabited

/-- How the preamble was chosen. -/
inductive PreambleKind where
  | bfrCfra
  | pdcchOrder
  | ltmCfra
  | dedicatedSsb
  | dedicatedCsi
  | siRequest
  | sib1Request
  | contentionBased (group : RaGroup)
  deriving Repr, DecidableEq, Inhabited

/-- Whether the preamble was selected by the MAC entity among the
contention-based Random Access Preambles. -/
def PreambleKind.isContentionBased : PreambleKind → Bool
  | .contentionBased _ => true
  | _ => false

/-- Result of the resource selection. -/
structure RaSelection where
  kind : PreambleKind
  preamble : Nat
  /-- The selected SSB (or the SSB quasi-colocated with a selected CSI-RS). -/
  ssb : Option Nat
  csiRs : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

/-- Group selection after switching from 2-step to 4-step RA (clause 5.1.2). -/
def group4AfterSwitch (cfg : RaConfig) (f : RaSelFacts) : RaGroup :=
  match f.groupSelectedBefore with
  | some g => g
  | none => if cfg.groupB4Configured && f.dedicatedMsgAIsGroupB then .b else .a

/-- The target power in force (clause 5.1.3): the second-RO SBFD ones come
first; otherwise `preambleReceivedTargetPower`, which for a procedure initiated
for SpCell beam failure recovery with `beamFailureRecoveryConfig` is the one
of that configuration (clause 5.1.1a). -/
def targetPower4 (cfg : RaConfig) (v : RaVars) : Int :=
  match v.roType, cfg.sbfdSingle, cfg.sbfdDual with
  | .second, some (some p), _ => p
  | .second, _, some p => p
  | _, _, _ => v.bfrTargetPower.getD cfg.preambleReceivedTargetPower

/-- Group selection for the first Msg3 transmission (clause 5.1.2). -/
def group4FirstMsg3 (cfg : RaConfig) (v : RaVars) (f : RaSelFacts) : RaGroup :=
  let target : Int := targetPower4 cfg v
  if cfg.groupB4Configured then
    if (decide (f.potentialSize > cfg.raMsg3SizeGroupA) &&
        decide (f.pathloss < v.pcmax - target - cfg.msg3DeltaPreamble -
          cfg.messagePowerOffsetGroupB4)) ||
       (f.ccchInitiated && decide (f.ccchSduSizePlusSubheader > cfg.raMsg3SizeGroupA))
    then .b else .a
  else .a

/-- Group selection for Msg3 retransmission keeps the first Msg3 group (clause 5.1.2). -/
def group4RetxMsg3 (f : RaSelFacts) : RaGroup := f.firstMsg3Group

/-- The Random Access Preambles group of a contention-based 4-step preamble
(clause 5.1.2). After a switch from 2-step the group already selected is kept
(else group B when it is configured and the dedicated MSGA TBS says so);
for the first Msg3, group B when it is configured and either the potential
Msg3 size exceeds `ra-Msg3SizeGroupA` with enough power headroom or the
procedure is for the CCCH and the CCCH SDU plus subheader exceeds
`ra-Msg3SizeGroupA`; group A otherwise; for a Msg3 retransmission the group of
the first Msg3. -/
@[req "REQ-38321-5.1.2-023" "REQ-38321-5.1.2-024" "REQ-38321-5.1.2-025" "REQ-38321-5.1.2-029"]
def group4 (cfg : RaConfig) (v : RaVars) (f : RaSelFacts) : RaGroup :=
  if f.switchedFrom2Step then group4AfterSwitch cfg f
  else if f.msg3BufferEmpty then group4FirstMsg3 cfg v f
  else group4RetxMsg3 f

/-- For the first Msg3, group B is selected when it is configured and the Msg3
size and pathloss, or the CCCH SDU size, call for it (clause 5.1.2). -/
@[req "REQ-38321-5.1.2-026"]
theorem group4_firstMsg3_b (cfg : RaConfig) (v : RaVars) (f : RaSelFacts)
    (hsw : f.switchedFrom2Step = false) (he : f.msg3BufferEmpty = true)
    (hg : cfg.groupB4Configured = true)
    (hc : (f.potentialSize > cfg.raMsg3SizeGroupA ∧
        f.pathloss < v.pcmax - targetPower4 cfg v - cfg.msg3DeltaPreamble -
          cfg.messagePowerOffsetGroupB4) ∨
      (f.ccchInitiated = true ∧ f.ccchSduSizePlusSubheader > cfg.raMsg3SizeGroupA)) :
    group4 cfg v f = .b := by
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [group4, group4FirstMsg3, hsw, he, hg, h1, h2]

/-- For the first Msg3, group A is selected when group B is not configured or
none of its criteria is met (clause 5.1.2). -/
@[req "REQ-38321-5.1.2-027" "REQ-38321-5.1.2-028"]
theorem group4_firstMsg3_a (cfg : RaConfig) (v : RaVars) (f : RaSelFacts)
    (hsw : f.switchedFrom2Step = false) (he : f.msg3BufferEmpty = true)
    (hc : cfg.groupB4Configured = false ∨
      (¬(f.potentialSize > cfg.raMsg3SizeGroupA ∧
          f.pathloss < v.pcmax - targetPower4 cfg v - cfg.msg3DeltaPreamble -
            cfg.messagePowerOffsetGroupB4) ∧
        ¬(f.ccchInitiated = true ∧ f.ccchSduSizePlusSubheader > cfg.raMsg3SizeGroupA))) :
    group4 cfg v f = .a := by
  rcases hc with hg | ⟨h1, h2⟩
  · simp [group4, group4FirstMsg3, hsw, he, hg]
  · simp [group4, group4FirstMsg3, hsw, he, h1, h2]

/-- Group selection for 2-step RA without contention-free 2-step resources (5.1.2a). -/
def group2NoCfra (cfg : RaConfig) (v : RaVars) (f : RaSelFacts) : RaGroup :=
  if cfg.groupB2Configured then
    if (decide (f.potentialSize > cfg.raMsgASizeGroupA) &&
        decide (f.pathloss < v.pcmax - cfg.msgAPreambleReceivedTargetPower -
          cfg.msgADeltaPreamble - cfg.messagePowerOffsetGroupB2)) ||
       (f.ccchInitiated && decide (f.ccchSduSizePlusSubheader > cfg.raMsgASizeGroupA))
    then .b else .a
  else .a

/-- Group selection for 2-step RA with contention-free 2-step resources (5.1.2a). -/
def group2WithCfra (cfg : RaConfig) (f : RaSelFacts) : RaGroup :=
  if cfg.groupB2Configured && f.dedicatedMsgAIsGroupB then .b else .a

/-- Keep the group already selected for an earlier MSGA transmission (5.1.2a). -/
def group2Earlier (f : RaSelFacts) : Option RaGroup := f.groupSelectedBefore

/-- The group of a contention-based 2-step preamble (clause 5.1.2a): a group
selected earlier in the procedure is kept; with contention-free 2-step
resources the dedicated MSGA TBS decides; otherwise as for 4-step with the
MSGA parameters. -/
@[req "REQ-38321-5.1.2-044" "REQ-38321-5.1.2-045" "REQ-38321-5.1.2-046" "REQ-38321-5.1.2-049"]
def group2 (cfg : RaConfig) (v : RaVars) (f : RaSelFacts) : RaGroup :=
  match group2Earlier f with
  | some g => g
  | none => if !f.cfra2Configured then group2NoCfra cfg v f else group2WithCfra cfg f

/-- With contention-free 2-step resources and no group selected yet, group B is
selected if it is configured and the dedicated MSGA TBS matches it, else group A
(clause 5.1.2a). -/
@[req "REQ-38321-5.1.2-047" "REQ-38321-5.1.2-048"]
theorem group2_cfra (cfg : RaConfig) (v : RaVars) (f : RaSelFacts)
    (he : f.groupSelectedBefore = none) (hc : f.cfra2Configured = true) :
    ((cfg.groupB2Configured = true ∧ f.dedicatedMsgAIsGroupB = true) → group2 cfg v f = .b) ∧
      (¬(cfg.groupB2Configured = true ∧ f.dedicatedMsgAIsGroupB = true) →
        group2 cfg v f = .a) := by
  have h : group2 cfg v f = group2WithCfra cfg f := by
    simp [group2, group2Earlier, he, hc]
  rw [h]
  unfold group2WithCfra
  cases cfg.groupB2Configured <;> cases f.dedicatedMsgAIsGroupB <;> simp

/-- The preamble that corresponds to the selected SSB among those determined by
`ra-PreambleStartIndex` (SI request) or `sib1-RA-PreambleStartIndex` (SIB1
request): the SSBs share the range from the start index in order, each with
`perSsb` preambles; the draw picks one of them (clause 5.1.2; see AMB-9613). -/
def siPreamble (startIndex perSsb ssbRank draw : Nat) : Nat :=
  startIndex + ssbRank * perSsb + draw % (max perSsb 1)

theorem siPreamble_in_range (startIndex perSsb ssbRank draw : Nat) (h : 0 < perSsb) :
    startIndex + ssbRank * perSsb ≤ siPreamble startIndex perSsb ssbRank draw ∧
    siPreamble startIndex perSsb ssbRank draw < startIndex + (ssbRank + 1) * perSsb := by
  unfold siPreamble
  have h1 : draw % (max perSsb 1) < perSsb := by
    rw [Nat.max_eq_left (by omega)]; exact Nat.mod_lt _ h
  constructor <;> (try omega)
  rw [Nat.add_mul, Nat.one_mul]; omega

/-- The preamble of the SI request or SIB1 request resources for the selected
SSB: the draw is the preamble chosen by the environment (`RaSelFacts.preamble`). -/
def siPre (f : RaSelFacts) : Nat :=
  match f.siPartition with
  | some (s, p, r) => siPreamble s p r f.preamble
  | none => f.preamble

/-- The `ra-PreambleIndex` configured for a reference signal in a list (0 if it has none). -/
def preambleOf (l : List (BeamRs × Nat)) (rs : BeamRs) : Nat := (l.lookup rs).getD 0

/-- A preamble of the selected group, picked among those associated with the selected SSB: every
one of them is reached by the same number of values of a uniform draw over a multiple of their
number (clauses 5.1.2 and 5.1.2a). -/
def drawCbPreamble (g : RaGroup) (f : RaSelFacts) : Nat :=
  let pool := match g with
    | .a => f.groupAPreambles
    | .b => f.groupBPreambles
  pool.getD (f.preambleDraw % pool.length) 0

/-- 4-step beam failure recovery contention-free resource selection (5.1.2): the preamble of the
selected SSB or CSI-RS, or, for a CSI-RS without `ra-PreambleIndex`, the preamble of the SSB of
`candidateBeamRSList` quasi-colocated with it. -/
def select4Bfr (rs : BeamRs) (f : RaSelFacts) : RaSelection :=
  match rs with
  | .ssb i => { kind := .bfrCfra, preamble := preambleOf f.bfrPreambles rs, ssb := some i }
  | .csiRs j =>
    match f.bfrPreambles.lookup rs with
    | none =>
      { kind := .bfrCfra, preamble := preambleOf f.bfrPreambles (.ssb f.qclSsb),
        ssb := some f.qclSsb, csiRs := some j }
    | some p => { kind := .bfrCfra, preamble := p, ssb := none, csiRs := some j }

/-- 4-step PDCCH-order resource selection (5.1.2). -/
def select4Pdcch (i : Nat) (f : RaSelFacts) : RaSelection :=
  { kind := .pdcchOrder, preamble := i, ssb := some f.pdcchSsb }

/-- 4-step (Enhanced) LTM Cell Switch Command MAC CE resource selection (5.1.2). -/
def select4Ltm (p s : Nat) : RaSelection :=
  { kind := .ltmCfra, preamble := p, ssb := some s }

/-- 4-step dedicated SSB resource selection (5.1.2). -/
def select4DedSsb (s : Nat) (f : RaSelFacts) : RaSelection :=
  { kind := .dedicatedSsb, preamble := preambleOf f.dedicatedPreambles (.ssb s), ssb := some s }

/-- 4-step dedicated CSI-RS resource selection (5.1.2). -/
def select4DedCsi (c : Nat) (f : RaSelFacts) : RaSelection :=
  { kind := .dedicatedCsi, preamble := preambleOf f.dedicatedPreambles (.csiRs c), ssb := none,
    csiRs := some c }

/-- 4-step SI request resource selection (5.1.2). -/
def select4SiReq (f : RaSelFacts) : RaSelection :=
  { kind := .siRequest, preamble := siPre f, ssb := some (f.ssbAbove.getD f.anySsb) }

/-- 4-step SIB1 request resource selection (5.1.2). -/
def select4Sib1Req (f : RaSelFacts) : RaSelection :=
  { kind := .sib1Request, preamble := siPre f, ssb := some (f.ssbAbove.getD f.anySsb) }

/-- 4-step contention-based resource selection (5.1.2). -/
def select4Cb (cfg : RaConfig) (v : RaVars) (f : RaSelFacts) : RaSelection :=
  { kind := .contentionBased (group4 cfg v f), preamble := drawCbPreamble (group4 cfg v f) f,
    ssb := some (f.ssbAbove.getD f.anySsb) }

/-- Random Access Resource selection for 4-step RA type (clause 5.1.2): the
first matching case of the specification decides how the preamble is chosen. -/
@[req "REQ-38321-5.1.2-002" "REQ-38321-5.1.2-003" "REQ-38321-5.1.2-004"]
def select4 (cfg : RaConfig) (v : RaVars) (trig : RaTrigger) (f : RaSelFacts) : RaSelection :=
  match trig, f.bfrCandidate with
  | .spCellBfr, some rs =>
    if f.bfrCfraAvailable then select4Bfr rs f
    else cb4 cfg v trig f
  | _, _ => cb4 cfg v trig f
where
  /-- Cases after the beam failure recovery one. -/
  cb4 (cfg : RaConfig) (v : RaVars) (trig : RaTrigger) (f : RaSelFacts) : RaSelection :=
    match trig with
    | .pdcchOrder i =>
      if i ≠ 0 then select4Pdcch i f
      else rest cfg v trig f
    | .ltmCandidatePdcchOrder _ i =>
      if i ≠ 0 then select4Pdcch i f
      else rest cfg v trig f
    | _ => rest cfg v trig f
  rest (cfg : RaConfig) (v : RaVars) (trig : RaTrigger) (f : RaSelFacts) : RaSelection :=
    match f.ltmCfra with
    | some (p, s) => select4Ltm p s
    | none =>
      -- Dedicated resources are not used when an LTM Cell Switch Command MAC CE
      -- provided contention-free resources or the procedure is LTM recovery.
      let dedSsb := if f.ltmExcludesDedicated then none else f.dedicatedSsb
      let dedCsi := if f.ltmExcludesDedicated then none else f.dedicatedCsi
      match dedSsb, dedCsi with
      | some s, _ => select4DedSsb s f
      | none, some c => select4DedCsi c f
      | none, none =>
        match trig with
        -- SI / SIB1 request without provided resources: contention-based.
        | .siRequest =>
          if f.siResources then select4SiReq f
          else select4Cb cfg v f
        | .sib1Request =>
          if f.sib1Resources then select4Sib1Req f
          else select4Cb cfg v f
        | _ => select4Cb cfg v f

/-- For an SI request with resources provided by RRC, and no LTM or dedicated
resources taking precedence, the SSB above the threshold (else any SSB) and its
preamble from the configured start index are selected (clause 5.1.2). -/
@[req "REQ-38321-5.1.2-013" "REQ-38321-5.1.2-014" "REQ-38321-5.1.2-015" "REQ-38321-5.1.2-016"]
theorem select4_siRequest (cfg : RaConfig) (v : RaVars) (f : RaSelFacts)
    (hl : f.ltmCfra = none)
    (hd : f.ltmExcludesDedicated = true ∨ (f.dedicatedSsb = none ∧ f.dedicatedCsi = none))
    (hs : f.siResources = true) :
    (select4 cfg v .siRequest f).kind = .siRequest ∧
      (select4 cfg v .siRequest f).ssb = some (f.ssbAbove.getD f.anySsb) ∧
      (∀ s p k, f.siPartition = some (s, p, k) →
        (select4 cfg v .siRequest f).preamble = siPreamble s p k f.preamble) := by
  have h : select4 cfg v .siRequest f = select4SiReq f := by
    rcases hd with hx | ⟨h1, h2⟩
    · simp [select4, select4.cb4, select4.rest, hl, hx, hs]
    · simp [select4, select4.cb4, select4.rest, hl, h1, h2, hs]
  rw [h]
  refine ⟨rfl, rfl, fun s p k hp => ?_⟩
  simp [select4SiReq, siPre, hp]

/-- For an SIB1 request with resources provided by RRC, and no LTM or dedicated
resources taking precedence, the SSB above the threshold (else any SSB) and its
preamble from the configured start index are selected (clause 5.1.2). -/
@[req "REQ-38321-5.1.2-017" "REQ-38321-5.1.2-018" "REQ-38321-5.1.2-019" "REQ-38321-5.1.2-020"]
theorem select4_sib1Request (cfg : RaConfig) (v : RaVars) (f : RaSelFacts)
    (hl : f.ltmCfra = none)
    (hd : f.ltmExcludesDedicated = true ∨ (f.dedicatedSsb = none ∧ f.dedicatedCsi = none))
    (hs : f.sib1Resources = true) :
    (select4 cfg v .sib1Request f).kind = .sib1Request ∧
      (select4 cfg v .sib1Request f).ssb = some (f.ssbAbove.getD f.anySsb) ∧
      (∀ s p k, f.siPartition = some (s, p, k) →
        (select4 cfg v .sib1Request f).preamble = siPreamble s p k f.preamble) := by
  have h : select4 cfg v .sib1Request f = select4Sib1Req f := by
    rcases hd with hx | ⟨h1, h2⟩
    · simp [select4, select4.cb4, select4.rest, hl, hx, hs]
    · simp [select4, select4.cb4, select4.rest, hl, h1, h2, hs]
  rw [h]
  refine ⟨rfl, rfl, fun s p k hp => ?_⟩
  simp [select4Sib1Req, siPre, hp]

private theorem select4_after_bfr (cfg : RaConfig) (v : RaVars) (trig : RaTrigger)
    (f : RaSelFacts) (hb : trig = .spCellBfr → f.bfrCandidate = none ∨ f.bfrCfraAvailable = false) :
    select4 cfg v trig f = select4.cb4 cfg v trig f := by
  unfold select4
  split
  · next rs hc =>
    rcases hb rfl with h | h
    · simp [h] at hc
    · simp [h]
  · rfl

private theorem select4_after_pdcch (cfg : RaConfig) (v : RaVars) (trig : RaTrigger)
    (f : RaSelFacts) (hb : trig = .spCellBfr → f.bfrCandidate = none ∨ f.bfrCfraAvailable = false)
    (hp : ∀ i, trig = .pdcchOrder i ∨ (∃ b, trig = .ltmCandidatePdcchOrder b i) → i = 0) :
    select4 cfg v trig f = select4.rest cfg v trig f := by
  rw [select4_after_bfr cfg v trig f hb]
  unfold select4.cb4
  split
  · next i => simp [hp i (Or.inl rfl)]
  · next b i => simp [hp i (Or.inr ⟨b, rfl⟩)]
  · rfl

/-- A non-zero `ra-PreambleIndex` of a PDCCH order, when the beam failure recovery case
does not apply, is used with the SSB signalled by the PDCCH (clause 5.1.2). -/
@[req "REQ-38321-5.1.2-005" "REQ-38321-5.1.2-006"]
theorem select4_pdcchOrder (cfg : RaConfig) (v : RaVars) (trig : RaTrigger) (f : RaSelFacts) (i : Nat)
    (ht : trig = .pdcchOrder i ∨ ∃ b, trig = .ltmCandidatePdcchOrder b i) (hi : i ≠ 0) :
    (select4 cfg v trig f).preamble = i ∧ (select4 cfg v trig f).ssb = some f.pdcchSsb := by
  have h : select4 cfg v trig f = select4Pdcch i f := by
    rcases ht with ht | ⟨b, ht⟩ <;>
      (rw [select4_after_bfr cfg v trig f (by simp [ht])]; simp [select4.cb4, ht, hi])
  rw [h]
  exact ⟨rfl, rfl⟩

/-- Else contention-free resources of an (Enhanced) LTM Cell Switch Command MAC CE, whose
SSB is above the threshold, give the preamble and the SSB it signals (clause 5.1.2). -/
@[req "REQ-38321-5.1.2-007" "REQ-38321-5.1.2-008"]
theorem select4_ltmCfra (cfg : RaConfig) (v : RaVars) (trig : RaTrigger) (f : RaSelFacts)
    (hb : trig = .spCellBfr → f.bfrCandidate = none ∨ f.bfrCfraAvailable = false)
    (hp : ∀ i, trig = .pdcchOrder i ∨ (∃ b, trig = .ltmCandidatePdcchOrder b i) → i = 0)
    (p s : Nat) (hl : f.ltmCfra = some (p, s)) :
    (select4 cfg v trig f).preamble = p ∧ (select4 cfg v trig f).ssb = some s := by
  have h : select4 cfg v trig f = select4Ltm p s := by
    rw [select4_after_pdcch cfg v trig f hb hp]
    simp [select4.rest, hl]
  rw [h]
  exact ⟨rfl, rfl⟩

/-- Else dedicated SSB resources of `rach-ConfigDedicated`, outside LTM recovery, give the
selected SSB and its `ra-PreambleIndex` (clause 5.1.2). -/
@[req "REQ-38321-5.1.2-009" "REQ-38321-5.1.2-010"]
theorem select4_dedicatedSsb (cfg : RaConfig) (v : RaVars) (trig : RaTrigger) (f : RaSelFacts)
    (hb : trig = .spCellBfr → f.bfrCandidate = none ∨ f.bfrCfraAvailable = false)
    (hp : ∀ i, trig = .pdcchOrder i ∨ (∃ b, trig = .ltmCandidatePdcchOrder b i) → i = 0)
    (s : Nat) (hl : f.ltmCfra = none) (he : f.ltmExcludesDedicated = false)
    (hs : f.dedicatedSsb = some s) :
    (select4 cfg v trig f).preamble = preambleOf f.dedicatedPreambles (.ssb s) ∧
      (select4 cfg v trig f).ssb = some s := by
  have h : select4 cfg v trig f = select4DedSsb s f := by
    rw [select4_after_pdcch cfg v trig f hb hp]
    simp [select4.rest, hl, he, hs]
  rw [h]
  exact ⟨rfl, rfl⟩

/-- Else dedicated CSI-RS resources of `rach-ConfigDedicated`, outside LTM recovery, give the
selected CSI-RS and its `ra-PreambleIndex` (clause 5.1.2). -/
@[req "REQ-38321-5.1.2-011" "REQ-38321-5.1.2-012"]
theorem select4_dedicatedCsi (cfg : RaConfig) (v : RaVars) (trig : RaTrigger) (f : RaSelFacts)
    (hb : trig = .spCellBfr → f.bfrCandidate = none ∨ f.bfrCfraAvailable = false)
    (hp : ∀ i, trig = .pdcchOrder i ∨ (∃ b, trig = .ltmCandidatePdcchOrder b i) → i = 0)
    (c : Nat) (hl : f.ltmCfra = none) (he : f.ltmExcludesDedicated = false)
    (hs : f.dedicatedSsb = none) (hc : f.dedicatedCsi = some c) :
    (select4 cfg v trig f).preamble = preambleOf f.dedicatedPreambles (.csiRs c) ∧
      (select4 cfg v trig f).csiRs = some c := by
  have h : select4 cfg v trig f = select4DedCsi c f := by
    rw [select4_after_pdcch cfg v trig f hb hp]
    simp [select4.rest, hl, he, hs, hc]
  rw [h]
  exact ⟨rfl, rfl⟩

/-- Else, for contention-based selection, the SSB above the threshold (else any SSB) is
taken and the preamble is drawn from the pool of the selected group (clause 5.1.2). -/
@[req "REQ-38321-5.1.2-021" "REQ-38321-5.1.2-022" "REQ-38321-5.1.2-030" "REQ-38321-5.1.2-031"]
theorem select4_contentionBased (cfg : RaConfig) (v : RaVars) (trig : RaTrigger) (f : RaSelFacts)
    (hb : trig = .spCellBfr → f.bfrCandidate = none ∨ f.bfrCfraAvailable = false)
    (hp : ∀ i, trig = .pdcchOrder i ∨ (∃ b, trig = .ltmCandidatePdcchOrder b i) → i = 0)
    (hl : f.ltmCfra = none)
    (hd : f.ltmExcludesDedicated = true ∨ (f.dedicatedSsb = none ∧ f.dedicatedCsi = none))
    (hsi : trig = .siRequest → f.siResources = false)
    (hsib : trig = .sib1Request → f.sib1Resources = false) :
    (select4 cfg v trig f).ssb = some (f.ssbAbove.getD f.anySsb) ∧
      (select4 cfg v trig f).preamble = drawCbPreamble (group4 cfg v f) f := by
  have h : select4 cfg v trig f = select4Cb cfg v f := by
    rw [select4_after_pdcch cfg v trig f hb hp]
    have hx : (if f.ltmExcludesDedicated then none else f.dedicatedSsb) = none ∧
        (if f.ltmExcludesDedicated then none else f.dedicatedCsi) = none := by
      rcases hd with h | ⟨h1, h2⟩
      · simp [h]
      · simp [h1, h2]
    simp only [select4.rest, hl, hx.1, hx.2]
    cases ht : trig with
    | siRequest => simp [hsi ht]
    | sib1Request => simp [hsib ht]
    | _ => rfl
  rw [h]
  exact ⟨rfl, rfl⟩

/-- 2-step dedicated SSB resource selection (5.1.2a). -/
def select2DedSsb (s : Nat) (f : RaSelFacts) : RaSelection :=
  { kind := .dedicatedSsb, preamble := preambleOf f.dedicatedPreambles (.ssb s), ssb := some s }

/-- 2-step contention-based resource selection (5.1.2a). -/
def select2Cb (cfg : RaConfig) (v : RaVars) (f : RaSelFacts) : RaSelection :=
  { kind := .contentionBased (group2 cfg v f), preamble := drawCbPreamble (group2 cfg v f) f,
    ssb := some (f.ssbAbove.getD f.anySsb) }

/-- Contention-free 2-step selection, unless the procedure recovers with an LTM candidate
configuration: an SSB with SS-RSRP above `msgA-RSRP-ThresholdSSB` amongst the associated SSBs
(each given with its measured SS-RSRP), the implementation choosing with `draw`; none when no
associated SSB is above the threshold. -/
@[req "REQ-38321-5.1.2-040"]
def msgASelectDedicatedSsb (ltmRecovery : Bool) (msgARsrpThresholdSsb : Int)
    (associated : List (Nat × Int)) (draw : Nat) : Option Nat :=
  let above := associated.filter fun p => decide (msgARsrpThresholdSsb < p.2)
  if ltmRecovery then none else (above[draw % above.length]?).map (·.1)

/-- Random Access Resource selection for 2-step RA type (clause 5.1.2a):
contention-free 2-step resources of `rach-ConfigDedicated` when the procedure is not a recovery
with an LTM candidate configuration and an SSB above `msgA-RSRP-ThresholdSSB` is associated with
them, else a contention-based preamble of the selected group. -/
def select2 (cfg : RaConfig) (v : RaVars) (f : RaSelFacts) : RaSelection :=
  match if f.ltmExcludesDedicated then none else f.dedicatedSsb with
  | some s => select2DedSsb s f
  | none => select2Cb cfg v f

/-- When `msgASelectDedicatedSsb` selects an SSB above the threshold, `select2` uses the
contention-free resource of that SSB, hence its `ra-PreambleIndex`. -/
@[req "REQ-38321-5.1.2-041"]
theorem select2_dedicatedSsb (cfg : RaConfig) (v : RaVars) (f : RaSelFacts) (ltmRecovery : Bool)
    (thr : Int) (associated : List (Nat × Int)) (draw s : Nat) (hl : f.ltmExcludesDedicated = false)
    (h : msgASelectDedicatedSsb ltmRecovery thr associated draw = some s) :
    select2 cfg v { f with dedicatedSsb := msgASelectDedicatedSsb ltmRecovery thr associated draw } =
      select2DedSsb s
        { f with dedicatedSsb := msgASelectDedicatedSsb ltmRecovery thr associated draw } := by
  simp [select2, hl, h]

/-- Without applicable contention-free 2-step resources, the SSB above the threshold (else
any SSB) is taken and the preamble is drawn from the pool of the selected group
(clause 5.1.2a). -/
@[req "REQ-38321-5.1.2-042" "REQ-38321-5.1.2-043" "REQ-38321-5.1.2-050" "REQ-38321-5.1.2-051"]
theorem select2_contentionBased (cfg : RaConfig) (v : RaVars) (f : RaSelFacts)
    (hd : f.ltmExcludesDedicated = true ∨ f.dedicatedSsb = none) :
    (select2 cfg v f).ssb = some (f.ssbAbove.getD f.anySsb) ∧
      (select2 cfg v f).preamble = drawCbPreamble (group2 cfg v f) f := by
  have h : select2 cfg v f = select2Cb cfg v f := by
    unfold select2
    rcases hd with h | h <;> simp [h]
  rw [h]
  exact ⟨rfl, rfl⟩

/-- The preamble is chosen among the contention-based preambles exactly when
no contention-free resource applies. -/
theorem select2_contentionBased_iff (cfg : RaConfig) (v : RaVars) (f : RaSelFacts) :
    (select2 cfg v f).kind.isContentionBased = true ↔
      f.ltmExcludesDedicated = true ∨ f.dedicatedSsb = none := by
  unfold select2
  cases f.ltmExcludesDedicated <;> cases h : f.dedicatedSsb <;>
    simp [select2DedSsb, select2Cb, PreambleKind.isContentionBased]

/-- The `preambleReceivedTargetPower` indicated to lower layers when a RAR is
received (4-step, clause 5.1.4): for an UL grant in SBFD symbols the SBFD
single or dual configuration value (single: its own value if configured, else
`preambleReceivedTargetPower`), else the value configured for the first PRACH
occasions. -/
def indicatedTargetPower4 (cfg : RaConfig) (v : RaVars) (ulInSbfd : Bool) : Int :=
  let base : Int := v.bfrTargetPower.getD cfg.preambleReceivedTargetPower
  if ulInSbfd then
    match cfg.sbfdSingle, cfg.sbfdDual with
    | some (some p), _ => p
    | some none, _ => base
    | none, some p => p
    | none, none => base
  else base

/-- The `msgA-PreambleReceivedTargetPower` indicated to lower layers when a
fallbackRAR or successRAR is received (clause 5.1.4a). -/
def indicatedTargetPower2 (cfg : RaConfig) : Int := cfg.msgAPreambleReceivedTargetPower

end FiveGLean.TS38321
