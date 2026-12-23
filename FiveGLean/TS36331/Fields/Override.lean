/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36331.Fields.Basic

/-!
# TS 36.331 clause 6: which value applies when a later release adds one

The field descriptions repeatedly say that a UE that receives a field with a
version suffix ignores the original one, and add conditions on which UE does so.
Each function here returns the value that the UE applies; `suffixed` is the
common rule (`FiveGLean.TS36331.Fields.Basic`).
-/

namespace FiveGLean.TS36331.Fields.Override

open FiveGLean.TS36331.Fields

/-! ## Radio resource configuration (6.3.2) -/

/-- Long DRX cycle start offset: the Release 13 version replaces the original. -/
@[req "REQ-36331-6.3.2-061"]
def longDrxStartOffset (base : Nat) (v1310 : Option Nat) : Nat := suffixed base v1310

/-- `codebookConfigNx` of the non-precoded CSI-RS: the Release 14 version
replaces the Release 13 one. -/
@[req "REQ-36331-6.3.2-039"]
def codebookConfigNx (r13 : Nat) (v1480 : Option Nat) : Nat := suffixed r13 v1480

/-- The non-zero power CSI-RS configuration identity. -/
@[req "REQ-36331-6.3.2-041"]
def csiRsConfigNzpId (r11 : Nat) (v1310 : Option Nat) : Nat := suffixed r11 v1310

/-- `discardTimerExt` replaces `discardTimer`. Values in milliseconds. -/
@[req "REQ-36331-6.3.2-069"]
def discardTimer (base : Nat) (ext : Option Nat) : Nat := suffixed base ext

/-- The QCL operation of the PDSCH. -/
@[req "REQ-36331-6.3.2-086"]
def qclOperation (base : Nat) (v1530 : Option Nat) : Nat := suffixed base v1530

/-- `pucch-ConfigDedicated-v1020` is ignored once the Release 13 configuration
is present. -/
@[req "REQ-36331-6.3.2-097"]
def pucchDedicatedInUse {α : Type} (v1020 r13 : Option α) : Option α :=
  match r13 with
  | some c => some c
  | none => v1020

theorem pucch_r13_wins {α : Type} (v r : α) : pucchDedicatedInUse (some v) (some r) = some r :=
  rfl

/-- The PRACH configuration of a high speed cell: the high speed fields replace
the configuration index and the frequency offset. -/
structure HighSpeedPrach where
  prachConfigIndex : Nat
  prachConfigIndexHighSpeed : Option Nat := none
  prachFreqOffset : Nat
  prachFreqOffsetHighSpeed : Option Nat := none
  rootSequenceIndex : Nat
  rootSequenceIndexHighSpeed : Option Nat := none
  zeroCorrelationZoneConfig : Nat
  zeroCorrelationZoneConfigHighSpeed : Option Nat := none

/-- `prach-ConfigIndex` in use. -/
@[req "REQ-36331-6.3.2-109"]
def HighSpeedPrach.index (c : HighSpeedPrach) : Nat :=
  suffixed c.prachConfigIndex c.prachConfigIndexHighSpeed

/-- `prach-FreqOffset` in use. -/
@[req "REQ-36331-6.3.2-110"]
def HighSpeedPrach.freqOffset (c : HighSpeedPrach) : Nat :=
  suffixed c.prachFreqOffset c.prachFreqOffsetHighSpeed

/-- The preamble set of the cell. -/
inductive PreambleSet where
  | unrestricted
  | restrictedTypeB
  deriving Repr, DecidableEq

/-- The preamble set and the root sequence index in use: with
`rootSequenceIndexHighSpeed` the restricted set of type B, on that index. -/
@[req "REQ-36331-6.3.2-111"]
def HighSpeedPrach.rootSequence (c : HighSpeedPrach) : PreambleSet × Nat :=
  match c.rootSequenceIndexHighSpeed with
  | some r => (.restrictedTypeB, r)
  | none => (.unrestricted, c.rootSequenceIndex)

/-- The same rule for `zeroCorrelationZoneConfigHighSpeed`. -/
@[req "REQ-36331-6.3.2-114"]
def HighSpeedPrach.zeroCorrelationZone (c : HighSpeedPrach) : PreambleSet × Nat :=
  match c.zeroCorrelationZoneConfigHighSpeed with
  | some z => (.restrictedTypeB, z)
  | none => (.unrestricted, c.zeroCorrelationZoneConfig)

theorem highSpeed_ignores_base_root (c : HighSpeedPrach) (r x y : Nat) :
    ({ c with rootSequenceIndexHighSpeed := some r, rootSequenceIndex := x } :
      HighSpeedPrach).rootSequence =
    ({ c with rootSequenceIndexHighSpeed := some r, rootSequenceIndex := y } :
      HighSpeedPrach).rootSequence := rfl

/-- Coverage enhancement mode of a BL UE or UE in enhanced coverage. -/
inductive CeMode where
  | a
  | b
  deriving Repr, DecidableEq

/-- `pucch-NumRepetitionCE-format2-r13` is ignored in CE mode B. -/
@[req "REQ-36331-6.3.2-117"]
def format2RepetitionInUse (mode : CeMode) (format2 : Option Nat) : Option Nat :=
  match mode with
  | .a => format2
  | .b => none

/-- A UE in CE mode B with extended PUCCH repetition uses the Release 14
format 1 value when it is signalled. -/
@[req "REQ-36331-6.3.2-118"]
def format1Repetition (mode : CeMode) (extendedRepetition : Bool) (r13 : Nat)
    (r14 : Option Nat) : Nat :=
  if mode == .b && extendedRepetition then suffixed r13 r14 else r13

/-- The Msg4 level 3 repetition of a BL or enhanced coverage UE with extended
repetition. -/
@[req "REQ-36331-6.3.2-119"]
def msg4Level3Repetition (blOrCe extendedRepetition : Bool) (r13 : Nat) (r14 : Option Nat) :
    Nat :=
  if blOrCe && extendedRepetition then suffixed r13 r14 else r13

/-- Only BL UEs and UEs in CE use `pusch-hoppingOffset-v1310`. -/
@[req "REQ-36331-6.3.2-123"]
def puschHoppingOffset (blOrCe : Bool) (base : Nat) (v1310 : Option Nat) : Nat :=
  if blOrCe then suffixed base v1310 else base

theorem non_ce_keeps_base_offset (b : Nat) (e : Option Nat) :
    puschHoppingOffset false b e = b := rfl

/-- `t-Reordering`, `t-Reordering-r15` and the Release 17 extension, in
milliseconds: the latest signalled one applies. -/
@[req "REQ-36331-6.3.2-175"]
def reorderingTimer (base : Nat) (r15 r17 : Option Nat) : Nat :=
  suffixed (suffixed base r15) r17

theorem r17_reordering_wins (b : Nat) (r : Option Nat) (e : Nat) :
    reorderingTimer b r (some e) = e := rfl

/-- The `t3xy` timers of `RLF-TimersAndConstants`: the Release 13 extensions
replace the Release 9 values. -/
@[req "REQ-36331-6.3.2-178"]
def rlfTimer (r9 : Nat) (v1310 v1330 : Option Nat) : Nat := suffixed (suffixed r9 v1310) v1330

/-- The special subframe pattern: `v1430` and `v1450` replace `v1130`, which
replaces the original field. -/
@[req "REQ-36331-6.3.2-195" "REQ-36331-6.3.2-196"]
def specialSubframePattern (base : Nat) (v1130 v1430 v1450 : Option Nat) : Nat :=
  match v1430, v1450 with
  | some p, _ => p
  | none, some p => p
  | none, none => suffixed base v1130

theorem special_pattern_v1430_ignores_older (b b' : Nat) (e e' : Option Nat) (p : Nat)
    (q : Option Nat) :
    specialSubframePattern b e (some p) q = specialSubframePattern b' e' (some p) q := rfl

/-! ## Messages (6.2.2) -/

/-- `dedicatedInfoNASList-r15` replaces the original list. -/
@[req "REQ-36331-6.2.2-020"]
def nasList (base : List Nat) (r15 : Option (List Nat)) : List Nat := suffixed base r15

/-- For `pSCellToAddMod` the Release 13 SCell index replaces the Release 12
one. -/
@[req "REQ-36331-6.2.2-026"]
def psCellIndex (r12 : Nat) (r13 : Option Nat) : Nat := suffixed r12 r13

/-- A BL UE or UE in CE uses `si-WindowLength-BR-r13`; every other UE ignores
it. Values in milliseconds. -/
@[req "REQ-36331-6.2.2-064" "REQ-36331-6.2.2-065"]
def siWindowLength (blOrCe : Bool) (base : Nat) (br : Option Nat) : Nat :=
  if blOrCe then suffixed base br else base

theorem non_br_ue_ignores_br_window (b : Nat) (br : Option Nat) :
    siWindowLength false b br = b := rfl

/-! ## System information (6.3.1) and MBMS (6.3.7) -/

/-- The SC-MCCH modification period: the Release 14 value replaces the Release
13 one. -/
@[req "REQ-36331-6.3.1-042"]
def scMcchModificationPeriod (r13 : Nat) (v1470 : Option Nat) : Nat := suffixed r13 v1470

/-- The SC-MCCH repetition period. -/
@[req "REQ-36331-6.3.1-043"]
def scMcchRepetitionPeriod (r13 : Nat) (v1470 : Option Nat) : Nat := suffixed r13 v1470

/-- `uac-AC1-SelectAssistInfo`: the Release 16 field replaces the Release 15
one. -/
@[req "REQ-36331-6.3.1-053"]
def ac1SelectAssistInfo {α : Type} (r15 : α) (r16 : Option α) : α := suffixed r15 r16

/-- The MCCH modification period. -/
@[req "REQ-36331-6.3.7-001"]
def mcchModificationPeriod (r9 : Nat) (v1430 : Option Nat) : Nat := suffixed r9 v1430

/-- The MCCH repetition period. -/
@[req "REQ-36331-6.3.7-002"]
def mcchRepetitionPeriod (r9 : Nat) (v1430 : Option Nat) : Nat := suffixed r9 v1430

/-- The MCH scheduling period: `v1430` or `v1900` replaces the Release 12
value. -/
@[req "REQ-36331-6.3.7-008"]
def mchSchedulingPeriod (r12 : Nat) (v1430 v1900 : Option Nat) : Nat :=
  suffixed (suffixed r12 v1430) v1900

/-! ## Mobility and measurements (6.3.4, 6.3.5) -/

/-- `ARFCN-ValueEUTRA-v9e0`: only the extension counts. -/
@[req "REQ-36331-6.3.4-003"]
def arfcn (original : Nat) (v9e0 : Option Nat) : Nat := suffixed original v9e0

/-- `FreqBandIndicator-v9e0`: only the extension counts. -/
@[req "REQ-36331-6.3.4-009"]
def freqBandIndicator (original : Nat) (v9e0 : Option Nat) : Nat := suffixed original v9e0

/-- `subcarrierSpacingSSB-r17` replaces the Release 16 field. -/
@[req "REQ-36331-6.3.5-013"]
def ssbSubcarrierSpacing (r16 : Nat) (r17 : Option Nat) : Nat := suffixed r16 r17

/-- `measDurationNR-r17` replaces the Release 16 field. -/
@[req "REQ-36331-6.3.5-024"]
def measDurationNr (r16 : Nat) (r17 : Option Nat) : Nat := suffixed r16 r17

/-- `ssb-PositionQCL-CommonNR-r17` replaces the Release 16 field. -/
@[req "REQ-36331-6.3.5-026"]
def ssbPositionQcl (r16 : Nat) (r17 : Option Nat) : Nat := suffixed r16 r17

/-- The RSRQ range: the extended `RSRQ-Range-v1250` value replaces the value
without suffix. -/
@[req "REQ-36331-6.3.5-070"]
def rsrqRange (original : Int) (v1250 : Option Int) : Int := suffixed original v1250

/-! ## Sidelink (6.3.8) -/

/-- A Release 12b discovery transmission frequency list replaces the Release 12
one, also when the latter was configured before. -/
@[req "REQ-36331-6.3.8-011"]
def discTfIndexList (r12 : Option (List Nat)) (r12b : Option (List Nat)) : Option (List Nat) :=
  match r12b with
  | some l => some l
  | none => r12

theorem r12b_replaces_stored_r12 (a b : List Nat) :
    discTfIndexList (some a) (some b) = some b := rfl

/-- `syncOffsetIndicator-v1430` replaces the Release 12 field. -/
@[req "REQ-36331-6.3.8-025"]
def syncOffsetIndicator (r12 : Nat) (v1430 : Option Nat) : Nat := suffixed r12 v1430

/-! ## Timers (6.3.6, 6.7.3.6) -/

/-- A UE in CE mode B uses the extended `t3xy` values. -/
@[req "REQ-36331-6.3.6-118"]
def ceTimer (supportsCeModeB : Bool) (base : Nat) (v1310 v1330 : Option Nat) : Nat :=
  if supportsCeModeB then suffixed (suffixed base v1310) v1330 else base

/-- A UE performing early data transmission for mobile originating traffic, or
uplink data transmission using preconfigured uplink resources, uses
`t300-r15`. -/
@[req "REQ-36331-6.3.6-119"]
def t300 (edtOrPurData : Bool) (base : Nat) (r15 : Option Nat) : Nat :=
  if edtOrPurData then suffixed base r15 else base

/-- NB-IoT: the Release 13.50 and 15.30 timer extensions replace the Release 13
`t300`, `t301`, `t310` and `t311` values. -/
@[req "REQ-36331-6.7.3.6-017"]
def nbTimer (r13 : Nat) (v1350 v1530 : Option Nat) : Nat := suffixed (suffixed r13 v1350) v1530

/-- NB-IoT: `t300-r15` for early data transmission or PUR with uplink data. -/
@[req "REQ-36331-6.7.3.6-018"]
def nbT300 (edtOrPurData : Bool) (base : Nat) (r15 : Option Nat) : Nat :=
  t300 edtOrPurData base r15

/-- The contention resolution timer of a UE performing early data
transmission. -/
@[req "REQ-36331-6.3.2-127"]
def contentionResolutionTimer (edt : Bool) (base : Nat) (r15 : Option Nat) : Nat :=
  if edt then suffixed base r15 else base

/-- The same for NB-IoT. -/
@[req "REQ-36331-6.7.3.2-049"]
def nbContentionResolutionTimer (edt : Bool) (base : Nat) (r15 : Option Nat) : Nat :=
  contentionResolutionTimer edt base r15

/-! ## NB-IoT radio configuration (6.7) -/

/-- `s-IntraSearchP-v1360` replaces the value without suffix. -/
@[req "REQ-36331-6.7.3.1-002"]
def sIntraSearchP (base : Int) (v1360 : Option Int) : Int := suffixed base v1360

/-- NB-IoT SIB31: `k-Mac-r19` replaces `k-Mac-r17`. -/
@[req "REQ-36331-6.7.3.1-022"]
def sib31KMac (r17 : Nat) (r19 : Option Nat) : Nat := suffixed r17 r19

/-- NB-IoT SIB33: `k-Mac-r19` replaces `k-Mac-r17`. -/
@[req "REQ-36331-6.7.3.1-023"]
def sib33KMac (r17 : Nat) (r19 : Option Nat) : Nat := suffixed r17 r19

/-- For TDD the UE uses `carrierFreqOffset-v1550` when present. -/
@[req "REQ-36331-6.7.3.2-006"]
def carrierFreqOffset (duplex : Duplex) (r13 : Int) (v1550 : Option Int) : Int :=
  if duplex == .tdd then suffixed r13 v1550 else r13

/-- `dl-GapPeriodicity-v1530` replaces the Release 13 value. -/
@[req "REQ-36331-6.7.3.2-013"]
def dlGapPeriodicity (r13 : Nat) (v1530 : Option Nat) : Nat := suffixed r13 v1530

/-- `drx-Cycle-v1430` replaces the Release 13 value. -/
@[req "REQ-36331-6.7.3.2-019"]
def nbDrxCycle (r13 : Nat) (v1430 : Option Nat) : Nat := suffixed r13 v1430

/-- `npdcch-StartSF-USS-v1530` replaces the Release 13 value. -/
@[req "REQ-36331-6.7.3.2-021"]
def npdcchStartSf (r13 : Nat) (v1530 : Option Nat) : Nat := suffixed r13 v1530

/-- With enhanced random access power control the first NPRACH parameter entry
uses `maxNumPreambleAttemptCE-r14`; the other entries keep the Release 13
value. -/
@[req "REQ-36331-6.7.3.2-027"]
def nbMaxPreambleAttempt (enhancedPowerControl : Bool) (entry r13 : Nat)
    (r14 : Option Nat) : Nat :=
  if enhancedPowerControl && entry == 0 then suffixed r13 r14 else r13

theorem later_entries_keep_r13 (b : Bool) (e r : Nat) (x : Option Nat) (h : e ≠ 0) :
    nbMaxPreambleAttempt b e r x = r := by
  simp [nbMaxPreambleAttempt, h]

/-- For TDD the UE uses `nprach-ParametersListTDD` and ignores the FDD list. -/
@[req "REQ-36331-6.7.3.2-028"]
def nprachParametersList {α : Type} (duplex : Duplex) (fdd tdd : List α) : List α :=
  if duplex == .tdd then tdd else fdd

/-- `preambleInitialReceivedTargetPower-v1450` replaces the value without
suffix (dBm). -/
@[req "REQ-36331-6.7.3.2-050"]
def initialTargetPower (base : Int) (v1450 : Option Int) : Int := suffixed base v1450

/-- `powerRampingParametersCE1` replaces the common ramping parameters in the
second repetition level (index 1). -/
@[req "REQ-36331-6.7.3.2-051"]
def nbPowerRamping {α : Type} (level : Nat) (common : α) (ce1 : Option α) : α :=
  if level == 1 then suffixed common ce1 else common

theorem ramping_elsewhere_common {α : Type} (l : Nat) (c : α) (e : Option α) (h : l ≠ 1) :
    nbPowerRamping l c e = c := by
  simp [nbPowerRamping, h]

/-- `t-ReorderingExt-r17` replaces `t-Reordering-r14`. -/
@[req "REQ-36331-6.7.3.2-058"]
def nbReorderingTimer (r14 : Nat) (r17 : Option Nat) : Nat := suffixed r14 r17

/-- NB-IoT `RLF-TimersAndConstants`: the `v1350` and `v1530` extensions replace
the Release 13 `t301`, `t311`. -/
@[req "REQ-36331-6.7.3.2-060"]
def nbRlfTimer (r13 : Nat) (v1350 v1530 : Option Nat) : Nat := nbTimer r13 v1350 v1530

end FiveGLean.TS36331.Fields.Override
