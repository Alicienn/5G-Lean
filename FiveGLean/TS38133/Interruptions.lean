/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38133.InterruptionTables

/-!
# TS 38.133 clause 8.2: interruptions

Rules of EN-DC (8.2.1), standalone CA (8.2.2), NE-DC (8.2.3) and NR-DC (8.2.4). Lengths come
from `FiveGLean.TS38133.InterruptionTables`; observed lengths and rates are the inputs.
-/

namespace FiveGLean.TS38133.Interruptions

open InterruptionTables

/-- An observed value is within a tabulated limit; a missing entry allows nothing. -/
def within (limit : Option Nat) (observed : Nat) : Bool :=
  match limit with
  | some l => decide (observed ≤ l)
  | none => false

/-! ## Applicability and interruption sources -/

/-- Radio access technology of a cell group's primary cell. -/
inductive Rat | eutra | nr
  deriving DecidableEq, Repr

@[req "REQ-38133-8.2.1.1-001"]
def appliesEnDc (pcell : Rat) : Bool := pcell == .eutra

@[req "REQ-38133-8.2.3.1-001" "REQ-38133-8.2.4.1-002"]
def appliesWithNrPCell (pcell : Rat) : Bool := pcell == .nr

/-- Without per-FR gaps any serving cell may cause an interruption to the victim; with per-FR
gaps only cells of the victim's frequency range. -/
@[req "REQ-38133-8.2.1.1-002" "REQ-38133-8.2.1.1-003" "REQ-38133-8.2.2.1-002"
  "REQ-38133-8.2.2.1-003"]
def mayInterrupt (perFrGap sameFr : Bool) : Bool := !perFrGap || sameFr

@[req "REQ-38133-8.2.3.1-002" "REQ-38133-8.2.3.1-003" "REQ-38133-8.2.4.1-003"
  "REQ-38133-8.2.4.1-004"]
def mayInterruptDc (perFrGap sameFr : Bool) : Bool := mayInterrupt perFrGap sameFr

theorem mayInterrupt_sameFr (perFr : Bool) : mayInterrupt perFr true = true := by
  cases perFr <;> rfl

/-- No interruption of RRC signalling or of the ACK/NACKs of the reconfiguration procedure. -/
@[req "REQ-38133-8.2.2.1-001" "REQ-38133-8.2.4.1-001"]
def mayInterruptNow (duringSignalling : Bool) : Bool := !duringSignalling

/-! ## DRX transitions -/

@[req "REQ-38133-8.2.1.2.1-001" "REQ-38133-8.2.1.2.2-001" "REQ-38133-8.2.3.2.1-001"
  "REQ-38133-8.2.3.2.2-001"]
def drxTransitionOk (async : Bool) (mu observed : Nat) : Bool :=
  within (drxTransition async mu) observed

@[req "REQ-38133-8.2.4.2.6-001" "REQ-38133-8.2.4.2.6-002" "REQ-38133-8.2.4.2.7-001"
  "REQ-38133-8.2.4.2.7-002"]
def nrdcDrxTransitionOk (async : Bool) (mu observed : Nat) : Bool :=
  drxTransitionOk async mu observed

/-! ## Configurations each clause applies to -/

@[req "REQ-38133-8.2.1.2.10-001" "REQ-38133-8.2.3.2.10-001"]
def dcSCellCountCovered (scells : Nat) : Bool := decide (scells ≤ 6)

@[req "REQ-38133-8.2.2.2.7-001"]
def saSCellCountCovered (scells : Nat) : Bool := decide (scells ≤ 7)

@[req "REQ-38133-8.2.4.2.8-001"]
def nrdcSCellCountCovered (fr1 fr2 : Nat) : Bool := decide (fr1 ≤ 1 ∧ fr2 ≤ 7)

@[req "REQ-38133-8.2.1.2.3-001" "REQ-38133-8.2.3.2.3-001"]
def appliesPSCell (psCellConfigured : Bool) : Bool := psCellConfigured

@[req "REQ-38133-8.2.1.2.4-001" "REQ-38133-8.2.3.2.4-001" "REQ-38133-8.2.3.2.20-001"]
def appliesOneSCell (psCellConfigured : Bool) (scells : Nat) : Bool :=
  psCellConfigured && scells == 1

@[req "REQ-38133-8.2.1.2.19-001" "REQ-38133-8.2.2.2.17-001" "REQ-38133-8.2.3.2.17-001"
  "REQ-38133-8.2.4.2.15-001"]
def appliesFastActivation (aperiodicCsiRsConfigured : Bool) (scells : Nat) : Bool :=
  aperiodicCsiRsConfigured && scells == 1

/-- Deactivated OD-SSB SCells: at least one, and OD-SSB is toggled on only one of them. -/
@[req "REQ-38133-8.2.1.2.21-001" "REQ-38133-8.2.1.2.21-002" "REQ-38133-8.2.2.2.22-001"
  "REQ-38133-8.2.2.2.22-002"]
def appliesOdSsbDeactivated (deactivatedOdSsb toggled : Nat) : Bool :=
  decide (1 ≤ deactivatedOdSsb ∧ toggled ≤ 1)

/-- One OD-SSB SCell activation: OD-SSB is on, or both commands share a MAC command. -/
@[req "REQ-38133-8.2.1.2.4-002" "REQ-38133-8.2.2.2.2-001"]
def appliesOdSsbActivation (odSsbActivated sameMacCommand : Bool) : Bool :=
  odSsbActivated || sameMacCommand

/-- A supplementary or ordinary uplink carrier is configured or removed. -/
@[req "REQ-38133-8.2.1.2.6-001" "REQ-38133-8.2.2.2.4-001" "REQ-38133-8.2.3.2.6-001"
  "REQ-38133-8.2.4.2.4-001"]
def appliesUlReconfiguration (configured deconfigured : Bool) : Bool :=
  configured || deconfigured

/-! ## SRS carrier based switching -/

/-- The conditions for SRS carrier switching. -/
structure SrsConditions where
  toActiveUlBwp : Bool
  sourceCellIndicated : Bool
  targetTriggered : Bool
  noHigherPriorityCollision : Bool
  noMeasurementCollision : Bool
  duplexRestrictionMet : Bool

def SrsConditions.met (c : SrsConditions) : Bool :=
  c.toActiveUlBwp && c.sourceCellIndicated && c.targetTriggered &&
    c.noHigherPriorityCollision && c.noMeasurementCollision && c.duplexRestrictionMet

/-- The source cell is the one indicated to the UE. -/
@[req "REQ-38133-8.2.1.2.12-001" "REQ-38133-8.2.2.2.9-001" "REQ-38133-8.2.3.2.11-001"
  "REQ-38133-8.2.4.2.9-001"]
def nrSourceIndicated (cellIndex carrier : Option Nat) : Bool :=
  cellIndex.isSome && carrier.isSome

@[req "REQ-38133-8.2.1.2.13-001" "REQ-38133-8.2.3.2.12-001"]
def eutraSourceIndicated (cellIndex : Option Nat) : Bool := cellIndex.isSome

@[req "REQ-38133-8.2.1.2.12-002" "REQ-38133-8.2.1.2.13-002" "REQ-38133-8.2.2.2.9-002"
  "REQ-38133-8.2.3.2.11-002"]
def mayPerformSrsSwitch (c : SrsConditions) : Bool := c.met

@[req "REQ-38133-8.2.3.2.12-002" "REQ-38133-8.2.4.2.9-002"]
def mayPerformSrsSwitchDc (c : SrsConditions) : Bool := mayPerformSrsSwitch c

theorem no_srs_switch_on_collision (c : SrsConditions)
    (h : c.noMeasurementCollision = false) : mayPerformSrsSwitch c = false := by
  simp [mayPerformSrsSwitch, SrsConditions.met, h]

/-- Intra-band switching uses the 200 µs rows whatever the UE's switching time; inter-band
switching in FR1 uses the UE's. -/
@[req "REQ-38133-8.2.1.2.12-003" "REQ-38133-8.2.2.2.9-003" "REQ-38133-8.2.3.2.11-003"
  "REQ-38133-8.2.4.2.9-003"]
def intraBandSrsTime (_ueTime : SrsTime) : SrsTime := .upTo200

@[req "REQ-38133-8.2.1.2.12-004" "REQ-38133-8.2.2.2.9-004" "REQ-38133-8.2.3.2.11-004"
  "REQ-38133-8.2.4.2.9-004"]
def interBandSrsTime (ueTime : SrsTime) : SrsTime := ueTime

/-! ## SRS antenna port switching -/

/-- No switching onto a higher priority uplink or onto NR measurements. -/
@[req "REQ-38133-8.2.1.2.18-001" "REQ-38133-8.2.2.2.16-001" "REQ-38133-8.2.3.2.15-008"
  "REQ-38133-8.2.4.2.14-001"]
def mayPerformAntennaSwitch (collidesPriorityUl collidesMeasurement : Bool) : Bool :=
  !collidesPriorityUl && !collidesMeasurement

/-- The two uplink transmit configurations as antenna ports on bands A and B. -/
@[req "REQ-38133-8.2.2.2.10E-001" "REQ-38133-8.2.2.2.10E-002"
  "REQ-38133-8.2.2.2.10E-003"]
def txConfigurations : List (Nat × Nat) := [(2, 1), (1, 2)]

/-! ## Dormant cells and deactivated PSCell -/

@[req "REQ-38133-8.2.1.2.15.1-001" "REQ-38133-8.2.2.2.12.1-001"
  "REQ-38133-8.2.3.2.13.1-001" "REQ-38133-8.2.4.2.13.1-001"]
def dormancyInterruptionInTime (start switchingDelay : Nat) : Bool :=
  decide (start ≤ switchingDelay)

/-- Missed ACK/NACK rate in permille due to CQI measurements on dormant SCells. -/
@[req "REQ-38133-8.2.1.2.15.2-001" "REQ-38133-8.2.2.2.12.2-001"
  "REQ-38133-8.2.3.2.13.2-001" "REQ-38133-8.2.4.2.13.2-001"]
def cqiLossOk (permille : Nat) : Bool := decide (permille ≤ 5)

/-- The same rate for RRM measurements on dormant SCells. -/
@[req "REQ-38133-8.2.1.2.15.3-001" "REQ-38133-8.2.2.2.12.3-001"
  "REQ-38133-8.2.3.2.13.3-001" "REQ-38133-8.2.4.2.13.3-001"]
def rrmLossOk (permille : Nat) : Bool := decide (permille ≤ 10)

@[req "REQ-38133-8.2.4.2.18-001"]
def deactivatedPSCellRlmLossOk (permille : Nat) : Bool := decide (permille ≤ 5)

/-- With RLM or BFD on the deactivated PSCell, RRM measurements on it cost at most 1 %. -/
@[req "REQ-38133-8.2.4.2.17-002"]
def deactivatedPSCellRrmLossOk (permille : Nat) : Bool := decide (permille ≤ 10)

@[req "REQ-38133-8.2.4.2.17-001"]
def deactivatedPSCellMeasurementOk (fr2Both fr2Aggressor : Bool) (mu observed : Nat) : Bool :=
  within (scellActivationX2 fr2Both fr2Aggressor mu) observed

@[req "REQ-38133-8.2.1.2.20-001" "REQ-38133-8.2.2.2.18-001" "REQ-38133-8.2.3.2.19-001"]
def odSsbInterruptionInTime (start odSsbDelay : Nat) : Bool := decide (start ≤ odSsbDelay)

/-! ## Measurements on a deactivated SCC -/

/-- The NR SCC measurement of EN-DC, NE-DC and NR-DC follows clause 8.2.2.2.3. -/
@[req "REQ-38133-8.2.1.2.5.1-001" "REQ-38133-8.2.3.2.5.1-001" "REQ-38133-8.2.4.2.3-001"]
def nrSccMeasurementClause : String := "8.2.2.2.3"

/-- Interruption budget for a measurement on a deactivated E-UTRA SCC: `X` slots across bands
or with the overlapping-band capability, otherwise `Y` slots plus the SMTC duration. -/
def eutraSccBudget (otherBandOrCapable : Bool) (x y smtcSlots : Nat) : Nat :=
  if otherBandOrCapable then x else y + smtcSlots

@[req "REQ-38133-8.2.1.2.5.2-001" "REQ-38133-8.2.1.2.5.3-001"
  "REQ-38133-8.2.1.2.5.4-001"]
def enDcEutraSccOk (otherBandOrCapable async : Bool) (mu smtcSlots observed : Nat) : Bool :=
  match eutraActivationX async mu, eutraActivationY async mu with
  | some x, some y => decide (observed ≤ eutraSccBudget otherBandOrCapable x y smtcSlots)
  | some x, none => otherBandOrCapable && decide (observed ≤ x)
  | _, _ => false

@[req "REQ-38133-8.2.3.2.5.2-001" "REQ-38133-8.2.3.2.5.3-001"
  "REQ-38133-8.2.3.2.5.4-001"]
def neDcEutraSccOk (otherBandOrCapable async : Bool) (mu smtcSlots observed : Nat) : Bool :=
  enDcEutraSccOk otherBandOrCapable async mu smtcSlots observed

/-- Which limit governs a measurement on a deactivated SCC in standalone CA. -/
inductive SccRule
  /-- Only immediately before and after an SMTC, table 8.2.2.2.2-1. -/
  | aroundSmtc
  /-- Within `X` slots of the SMTC duration, table 8.2.2.2.3-1. -/
  | extendedSmtc
  deriving DecidableEq, Repr

/-- The relation of a victim cell to the measured deactivated SCell. -/
inductive Band
  | otherBand
  | contiguous
  /-- Non-contiguous in the same FR1 band; `collocatedAssumption` is true when the
  non-collocated capability is absent or `nonCollocatedTypeNR-CA-r18` is provided. -/
  | nonContiguous (collocatedAssumption : Bool)
  deriving DecidableEq, Repr

@[req "REQ-38133-8.2.2.2.3-001" "REQ-38133-8.2.2.2.3-002" "REQ-38133-8.2.2.2.3-003"
  "REQ-38133-8.2.2.2.3-004"]
def sccRule : Band → SccRule
  | .otherBand => .aroundSmtc
  | .contiguous => .extendedSmtc
  | .nonContiguous collocated => if collocated then .extendedSmtc else .aroundSmtc

/-- Value of `nonCollocatedTypeNR-CA-v1900`. -/
inductive CollocationType | type1 | type4
  deriving DecidableEq, Repr

/-- Release-19 UEs with four layers in TDD: type 4 limits interruptions to the SMTC edges. -/
@[req "REQ-38133-8.2.2.2.3-005" "REQ-38133-8.2.2.2.3-006" "REQ-38133-8.2.2.2.3-007"]
def sccRuleFourLayers (t : Option CollocationType) : SccRule :=
  if t = some .type4 then .aroundSmtc else .extendedSmtc

@[req "REQ-38133-8.2.2.2.3-008" "REQ-38133-8.2.2.2.3-009"]
def sccRuleTwoLayers (r18Provided : Bool) : SccRule :=
  if r18Provided then .extendedSmtc else .aroundSmtc

/-- The limit of each rule in slots; `smtcSlots` is the longest SMTC duration in slots. -/
def sccRuleOk (r : SccRule) (fr2Both fr2Aggressor : Bool) (mu smtcSlots observed : Nat) :
    Bool :=
  match r with
  | .aroundSmtc => within (scellActivationX2 fr2Both fr2Aggressor mu) observed
  | .extendedSmtc =>
    within ((intraBandSccMeasurement mu).map fun p => p.2 + smtcSlots) observed

/-- OD-SSB fast measurement window: no interruption within it, the other rules at its edges. -/
@[req "REQ-38133-8.2.2.2.3-010"]
def fmwOk (insideWindow : Bool) (r : SccRule) (fr2Both fr2Aggressor : Bool)
    (mu smtcSlots observed : Nat) : Bool :=
  if insideWindow then observed == 0
  else sccRuleOk r fr2Both fr2Aggressor mu smtcSlots observed

@[req "REQ-38133-8.2.2.2.3-011"]
def outsideFmwClause : String := "8.2.2.3"

/-! ## SFTD measurements -/

@[req "REQ-38133-8.2.2.2.6-001" "REQ-38133-8.2.2.2.6-003" "REQ-38133-8.2.2.2.6-005"]
def sftdShareOk (withRsrp : Bool) (smtcMs interrupted total : Nat) : Bool :=
  match sftdPermille withRsrp smtcMs with
  | some p => decide (interrupted * 1000 ≤ p * total)
  | none => false

@[req "REQ-38133-8.2.2.2.6-002" "REQ-38133-8.2.2.2.6-004" "REQ-38133-8.2.2.2.6-006"]
def sftdLengthOk (mu observed : Nat) : Bool := within (sftdLength mu) observed

/-! ## PDCCH-ordered RACH towards an LTM cell -/

@[req "REQ-38133-8.2.2.2.20-001" "REQ-38133-8.2.2.2.20-002"]
def mayInterruptOnRachOccasion (indicatesInterruption : Bool) : Bool := indicatesInterruption

/-! ## ACK/NACKs during E-UTRA CGI identification -/

/-- The conditions under which the minimum number of ACK/NACKs is required. -/
structure CgiConditions where
  continuousDlData : Bool
  drxUsed : Bool
  gapsConfigured : Bool
  codeWordsPerSlot : Nat
  ackSlots : Nat
  smtcPeriodMs : Nat

@[req "REQ-38133-8.2.1.2.17-002" "REQ-38133-8.2.2.2.15-002" "REQ-38133-8.2.3.2.15-002"
  "REQ-38133-8.2.4.2.12-002"]
def CgiConditions.data (c : CgiConditions) : Bool := c.continuousDlData

@[req "REQ-38133-8.2.1.2.17-003" "REQ-38133-8.2.2.2.15-003" "REQ-38133-8.2.3.2.15-003"
  "REQ-38133-8.2.4.2.12-003"]
def CgiConditions.noDrx (c : CgiConditions) : Bool := !c.drxUsed

@[req "REQ-38133-8.2.1.2.17-004" "REQ-38133-8.2.2.2.15-004" "REQ-38133-8.2.3.2.15-004"
  "REQ-38133-8.2.4.2.12-004"]
def CgiConditions.noGaps (c : CgiConditions) : Bool := !c.gapsConfigured

@[req "REQ-38133-8.2.1.2.17-005" "REQ-38133-8.2.2.2.15-005" "REQ-38133-8.2.3.2.15-005"
  "REQ-38133-8.2.4.2.12-005"]
def CgiConditions.oneCodeWord (c : CgiConditions) : Bool := c.codeWordsPerSlot == 1

@[req "REQ-38133-8.2.1.2.17-006" "REQ-38133-8.2.2.2.15-006" "REQ-38133-8.2.3.2.15-006"
  "REQ-38133-8.2.4.2.12-006"]
def CgiConditions.twoSlotFeedback (c : CgiConditions) : Bool := c.ackSlots == 2

@[req "REQ-38133-8.2.1.2.17-007" "REQ-38133-8.2.2.2.15-007" "REQ-38133-8.2.3.2.15-007"
  "REQ-38133-8.2.4.2.12-007"]
def CgiConditions.smtc20 (c : CgiConditions) : Bool := c.smtcPeriodMs == 20

def CgiConditions.hold (c : CgiConditions) : Bool :=
  c.data && c.noDrx && c.noGaps && c.oneCodeWord && c.twoSlotFeedback && c.smtc20

/-- Under the conditions, at least the tabulated number of ACK/NACKs is sent. -/
@[req "REQ-38133-8.2.1.2.17-001" "REQ-38133-8.2.2.2.15-001" "REQ-38133-8.2.3.2.15-001"
  "REQ-38133-8.2.4.2.12-001"]
def cgiAcksOk (c : CgiConditions) (tdd tddFr2 : Bool) (scsKhz sent : Nat) : Bool :=
  !c.hold ||
    match minAckNacks tdd tddFr2 scsKhz with
    | some m => decide (m ≤ sent)
    | none => true

example : sccRule (.nonContiguous false) = .aroundSmtc := by decide
example : sftdShareOk false 5 114 1000 = true := by decide
example : sftdShareOk false 5 115 1000 = false := by decide

end FiveGLean.TS38133.Interruptions
