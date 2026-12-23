/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36331.Fields.Basic

/-!
# TS 36.331 clause 6.3.2: conditional presence in the radio resource configuration

Each condition of the conditional presence tables is a function from the
configuration that decides it to what the field has to be.
-/

namespace FiveGLean.TS36331.Fields.PresenceDedicated

open FiveGLean.TS36331.Fields

/-- A signalled `SetupRelease` value, or nothing. -/
inductive SetupRelease where
  | absent
  | setup
  | release
  deriving Repr, DecidableEq

/-! ## AntennaInfo -/

/-- Condition `TM`: mandatory for transmission modes 3 to 6. -/
@[req "REQ-36331-6.3.2-001"]
def tm (transmissionMode : Nat) : Presence :=
  mandatoryElseDelete ([3, 4, 5, 6].contains transmissionMode)

/-- Condition `TM8`: optional for TM8, deleted when the dedicated antenna
information is signalled with another mode, otherwise just absent. -/
@[req "REQ-36331-6.3.2-002"]
def tm8 (dedicatedIncluded : Bool) (transmissionMode : Nat) : Presence :=
  if dedicatedIncluded then
    if transmissionMode == 8 then .optional .or else .notPresent true
  else .notPresent false

/-- Condition `TMX`: `transmissionMode-r10` decides between mandatory, optional
and deleted. -/
@[req "REQ-36331-6.3.2-003"]
def tmx (transmissionModeR10 : Nat) : Presence :=
  if [3, 4, 5, 6].contains transmissionModeR10 then .mandatory
  else optionalElseDelete ([8, 9].contains transmissionModeR10) .or

theorem tmx_never_optional_for_low_modes : ∀ m ∈ [3, 4, 5, 6], tmx m = .mandatory := by
  decide

/-! ## CQI report configuration -/

/-- Condition `cqi-Setup` of `CQI-ReportConfig`: nothing for an SCell other
than the PSCell; otherwise it follows `cqi-ReportPeriodic`. -/
@[req "REQ-36331-6.3.2-013"]
def cqiSetup (scellNotPsCell : Bool) (periodic : SetupRelease) : Presence :=
  if scellNotPsCell then .notPresent false
  else match periodic with
    | .setup => .optional .or
    | .release => .notPresent true
    | .absent => .notPresent false

/-- Condition `PMIRI`. -/
@[req "REQ-36331-6.3.2-014"]
def pmiRi (periodic : SetupRelease) (aperiodicModeIncluded : Bool) : Presence :=
  if periodic == .setup || aperiodicModeIncluded then .optional .or
  else if periodic == .release then .notPresent true
  else .notPresent false

/-- Condition `PMIRIPCell`, on `CQI-ReportConfig-r10`. -/
@[req "REQ-36331-6.3.2-015"]
def pmiRiPCell (periodic aperiodic : SetupRelease) : Presence :=
  if periodic == .setup || aperiodic == .setup then .optional .or
  else if periodic == .release && aperiodic == .release then .notPresent true
  else .notPresent false

/-- Condition `PMIRISCell`, on `CQI-ReportConfigSCell`. -/
@[req "REQ-36331-6.3.2-016"]
def pmiRiSCell (periodicSCell : SetupRelease) (aperiodicModeIncluded : Bool) : Presence :=
  pmiRi periodicSCell aperiodicModeIncluded

theorem pmiRi_release_keeps_when_aperiodic (s : SetupRelease) :
    pmiRi s true = .optional .or := by
  cases s <;> rfl

/-! ## Wake-up signals -/

/-- `GWUS-Config` condition `ProbabilityBased`. -/
@[req "REQ-36331-6.3.2-049"]
def gwusProbabilityBased (groupSelectionByPagingProbability : Bool) : Presence :=
  mandatoryElseDelete groupSelectionByPagingProbability

/-- `GWUS-Config` condition `TimeOffset`. -/
@[req "REQ-36331-6.3.2-050"]
def gwusTimeOffset (timeOffsetEDrxLongPresent : Bool) : Presence :=
  optionalElseDelete timeOffsetEDrxLongPresent .op

/-! ## PDCP -/

/-- Condition `Rlc-AM4` of `PDCP-Config`: the two cases of setup and of
reconfiguration at handover or first reconfiguration after re-establishment;
otherwise the existing value is kept. -/
@[req "REQ-36331-6.3.2-082"]
def rlcAm4 (setupForAmBearer handoverOrFirstAfterReestablishment : Bool) : Presence :=
  if setupForAmBearer then .optional .on
  else if handoverOrFirstAfterReestablishment then .optional .op
  else .notPresent false

theorem rlcAm4_keeps_value_otherwise {α : Type} (s : Option α) :
    (rlcAm4 false false).stored s none = s := rfl

/-! ## PDSCH and dedicated physical configuration -/

/-- `PDSCH-Config` condition `TypeC`. -/
@[req "REQ-36331-6.3.2-090"]
def typeC (qclOperationTypeC : Bool) : Presence := optionalElseDelete qclOperationTypeC .on

/-- Condition `AperiodicSRS`: optional only without the Release 10 aperiodic
sounding configuration. -/
@[req "REQ-36331-6.3.2-099"]
def aperiodicSrs (aperiodicR10Present : Bool) : Presence :=
  optionalElseDelete (!aperiodicR10Present) .on

/-- Condition `AperiodicSRSExt`, for the UpPTS extension of Release 13. -/
@[req "REQ-36331-6.3.2-100"]
def aperiodicSrsExt (aperiodicUpPtsExtR13Present : Bool) : Presence :=
  optionalElseDelete (!aperiodicUpPtsExtR13Present) .on

/-- Condition `NTN`. -/
@[req "REQ-36331-6.3.2-101"]
def ntn (ntnCell : Bool) : Presence := optionalElseDelete ntnCell .on

/-- Condition `PeriodicSRS`. -/
@[req "REQ-36331-6.3.2-102"]
def periodicSrs (dedicatedR10Present : Bool) : Presence :=
  optionalElseDelete (!dedicatedR10Present) .on

/-- Condition `PeriodicSRSPCell`. -/
@[req "REQ-36331-6.3.2-103"]
def periodicSrsPCell (dedicatedPresent : Bool) : Presence :=
  optionalElseDelete (!dedicatedPresent) .on

/-- Condition `PeriodicSRSExt`. -/
@[req "REQ-36331-6.3.2-104"]
def periodicSrsExt (dedicatedUpPtsExtR13Present : Bool) : Presence :=
  optionalElseDelete (!dedicatedUpPtsExtR13Present) .on

/-- Condition `PUCCH-Format4or5`: present with `pucch-Format-v1370` set up,
exactly when a Release 13 configuration uses format 4 or 5. -/
@[req "REQ-36331-6.3.2-105"]
def pucchFormat4or5 (dedicatedR13Configured : Bool) (format : Option Nat) : Presence :=
  mandatoryElseDelete (dedicatedR13Configured && (format == some 4 || format == some 5))

/-- Condition `SRS-Trigger-TypeA` of `PhysicalConfigDedicated`. -/
@[req "REQ-36331-6.3.2-106"]
def srsTriggerTypeA (typeAGroupPresent : Bool) : Presence :=
  mandatoryElseDelete typeAGroupPresent

/-- Condition `SRS-Trigger-TypeA` of `SRS-TPC-PDCCH-Config`. -/
@[req "REQ-36331-6.3.2-194"]
def srsTpcTriggerTypeA (typeAGroupPresent : Bool) : Presence :=
  mandatoryElseDelete typeAGroupPresent

/-! ## PUCCH, PUR, random access -/

/-- `PUCCH-Config` condition `TDD`: mandatory for TDD without `pucch-Format`,
absent and deleted with `pucch-Format` or for FDD. -/
@[req "REQ-36331-6.3.2-120" "REQ-36331-6.3.2-121"]
def pucchTdd (duplex : Duplex) (pucchFormatPresent : Bool) : Presence :=
  mandatoryElseDelete (duplex == .tdd && !pucchFormatPresent)

theorem pucchTdd_fdd_deletes (f : Bool) : pucchTdd .fdd f = .notPresent true := by
  cases f <;> rfl

/-- `PUR-Config` condition `SubPRB`. -/
@[req "REQ-36331-6.3.2-122"]
def subPrb (subPrbAllocation : Bool) : Presence := optionalElseDelete subPrbAllocation .on

/-- `RACH-ConfigCommon` condition `EDT`. -/
@[req "REQ-36331-6.3.2-128"]
def rachEdt (cpEdt upEdt : Bool) : Presence := mandatoryElseDelete (cpEdt || upEdt)

/-- `RACH-ConfigCommon` condition `EDT-OR`. -/
@[req "REQ-36331-6.3.2-129"]
def rachEdtOr (cpEdt upEdt : Bool) : Presence := optionalElseDelete (cpEdt || upEdt) .or

theorem edt_conditions_agree (c u : Bool) :
    (rachEdt c u = .notPresent true) ↔ (rachEdtOr c u = .notPresent true) := by
  cases c <;> cases u <;> decide

/-! ## Common radio resource configuration -/

/-- Condition `EDT` of `RadioResourceConfigCommon`. -/
@[req "REQ-36331-6.3.2-143"]
def commonEdt (edtParametersPresent : Bool) : Presence :=
  optionalElseDelete edtParametersPresent .or

/-- Condition `TDD`: optional for TDD, deleted for FDD. -/
@[req "REQ-36331-6.3.2-144"]
def commonTdd (duplex : Duplex) : Presence := optionalElseDelete (duplex == .tdd) .on

/-- Condition `TDD2`. -/
@[req "REQ-36331-6.3.2-145"]
def tdd2 (tddConfigR10Present : Bool) : Presence := optionalElseDelete tddConfigR10Present .or

/-- Condition `TDD3`. -/
@[req "REQ-36331-6.3.2-146"]
def tdd3 (tddConfigPresent : Bool) : Presence := optionalElseDelete tddConfigPresent .or

/-- Condition `TDD-OR-NoR11`: only for TDD without `prach-ConfigSCell-r11`. -/
@[req "REQ-36331-6.3.2-147"]
def tddOrNoR11 (duplex : Duplex) (prachConfigSCellR11Present : Bool) : Presence :=
  optionalElseDelete (duplex == .tdd && !prachConfigSCellR11Present) .or

/-- Condition `TDDSCell`: mandatory for TDD, deleted for FDD and LAA SCells. -/
@[req "REQ-36331-6.3.2-148"]
def tddSCell (duplex : Duplex) (laa : Bool) : Presence :=
  mandatoryElseDelete (duplex == .tdd && !laa)

/-- Condition `UL` of an SCell or PSCell common configuration. -/
@[req "REQ-36331-6.3.2-149"]
def ulCommon (inStag psCell pucchSCell ulConfigured : Bool) : Presence :=
  optionalElseDelete ((inStag || psCell || pucchSCell) && ulConfigured) .or

/-- Condition `ULSCell`: absent for the PSCell, otherwise as `UL` for STAG
members. -/
@[req "REQ-36331-6.3.2-150"]
def ulSCell (psCell inStag ulConfigured : Bool) : Presence :=
  if psCell then .notPresent false else optionalElseDelete (inStag && ulConfigured) .or

/-- Condition `ULSRS`. -/
@[req "REQ-36331-6.3.2-151"]
def ulSrs (ulConfigR10Present : Bool) : Presence :=
  optionalElseDelete (!ulConfigR10Present) .or

/-! ## TDD-only fields -/

/-- `SoundingRS-UL-Config` condition `TDD`. -/
@[req "REQ-36331-6.3.2-186"]
def srsTdd (duplex : Duplex) : Presence := optionalElseDelete (duplex == .tdd) .or

/-- `SPS-Config` condition `TDD`. -/
@[req "REQ-36331-6.3.2-191"]
def spsTdd (duplex : Duplex) : Presence := optionalElseDelete (duplex == .tdd) .or

/-- In FDD these fields are deleted, whatever was stored. -/
theorem tdd_only_fields_cleared_in_fdd {α : Type} (s : Option α) :
    (commonTdd .fdd).stored s none = none ∧ (srsTdd .fdd).stored s none = none ∧
      (spsTdd .fdd).stored s none = none :=
  ⟨rfl, rfl, rfl⟩

end FiveGLean.TS36331.Fields.PresenceDedicated
