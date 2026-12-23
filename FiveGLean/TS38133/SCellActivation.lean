/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38133.Interruptions

/-!
# TS 38.133 clause 8.3: SCell activation and deactivation delay

Deadlines and interruption windows are slot numbers for a numerology `µ` (`2 ^ µ` slots per
millisecond). `T_HARQ` is given in slots, every other duration in milliseconds. The component
durations (`T_activation_time`, `T_CSI_Reporting`, ...) are inputs.
-/

namespace FiveGLean.TS38133.SCellActivation

/-- Slots in `ms` milliseconds. -/
def slots (mu ms : Nat) : Nat := ms * 2 ^ mu

/-- The deployments of the general clause. -/
inductive Deployment | enDc | saCa | neDc | nrDc
  deriving DecidableEq, Repr

@[req "REQ-38133-8.3.1-001" "REQ-38133-8.3.1-002"]
def applies (_d : Deployment) : Bool := true

/-! ## Which clause applies to a configuration -/

/-- One SCell is activated (clauses 8.3.2, 8.3.2A, 8.3.16, 8.3.17). -/
@[req "REQ-38133-8.3.2-001" "REQ-38133-8.3.2A-001" "REQ-38133-8.3.16-001"
  "REQ-38133-8.3.17-002"]
def appliesSingleActivation (configured activated : Nat) : Bool :=
  decide (1 ≤ configured ∧ activated = 1)

@[req "REQ-38133-8.3.2-005" "REQ-38133-8.3.2A-002" "REQ-38133-8.3.16-003"
  "REQ-38133-8.3.17-003"]
def delayDependsOnConditions (known contiguous ssbAvailable : Bool) : Bool × Bool × Bool :=
  (known, contiguous, ssbAvailable)

@[req "REQ-38133-8.3.19-001" "REQ-38133-8.3.19-002" "REQ-38133-8.3.26-002"]
def appliesOdSsbActivation (onDemandSsb : Bool) (odSsbSCells activated : Nat) : Bool :=
  onDemandSsb && decide (1 ≤ odSsbSCells ∧ activated = 1)

@[req "REQ-38133-8.3.16-002"]
def appliesAperiodicCsiRs (provided : Bool) : Bool := provided

@[req "REQ-38133-8.3.17-001" "REQ-38133-8.3.26-001"]
def appliesL3UnknownCell (supportsL3 reportConfigured validResults : Bool) : Bool :=
  supportsL3 && reportConfigured && validResults

@[req "REQ-38133-8.3.3-001"]
def appliesSingleDeactivation (configured deactivated : Nat) : Bool :=
  decide (1 ≤ configured ∧ deactivated = 1)

@[req "REQ-38133-8.3.8-001" "REQ-38133-8.3.23-001" "REQ-38133-8.3.7-001"
  "REQ-38133-8.3.22-001"]
def appliesMultiple (configured : Nat) : Bool := decide (1 < configured)

@[req "REQ-38133-8.3.14-001" "REQ-38133-8.3.12-001" "REQ-38133-8.3.23-003"
  "REQ-38133-8.3.25-001"]
def appliesPucchSCell (pucchSCells : Nat) : Bool := pucchSCells == 1

@[req "REQ-38133-8.3.13-001" "REQ-38133-8.3.15-001"]
def appliesPucchSCellWithOthers (multiple pucchSCell oneMacCommand : Bool) : Bool :=
  multiple && pucchSCell && oneMacCommand

@[req "REQ-38133-8.3.18-001"]
def appliesL3Multiple (scells : Nat) (supportsL3 reportConfigured : Bool) : Bool :=
  decide (1 < scells) && supportsL3 && reportConfigured

@[req "REQ-38133-8.3.20-001"]
def appliesOdSsbSCell (onDemandSsb : Bool) (scells : Nat) : Bool :=
  onDemandSsb && decide (1 ≤ scells)

@[req "REQ-38133-8.3.22-011" "REQ-38133-8.3.7-011"]
def multipleDelayDependsOnConditions (known sameBandActive : Bool) : Bool × Bool :=
  (known, sameBandActive)

/-! ## Conditions for activating several SCells at once -/

/-- The situation while several SCells are activated or directly activated. -/
structure MultiContext where
  commands : Nat
  otherSCellChange : Bool
  eutraSCellChange : Bool
  unknownSCellsCovered : Bool

/-- A single command and no competing SCell operation. -/
@[req "REQ-38133-8.3.7-002" "REQ-38133-8.3.7-003" "REQ-38133-8.3.7-004"
  "REQ-38133-8.3.7-005"]
def multiConditions (c : MultiContext) : Bool :=
  c.commands == 1 && !c.otherSCellChange && !c.eutraSCellChange && c.unknownSCellsCovered

@[req "REQ-38133-8.3.7-006" "REQ-38133-8.3.22-006" "REQ-38133-8.3.9-008"
  "REQ-38133-8.3.13-006"]
def unknownCovered (servingOrKnownOnSameBand : Bool) : Bool := servingOrKnownOnSameBand

@[req "REQ-38133-8.3.22-002" "REQ-38133-8.3.22-003" "REQ-38133-8.3.22-004"
  "REQ-38133-8.3.22-005"]
def multiConditionsOdSsb (c : MultiContext) : Bool := multiConditions c

@[req "REQ-38133-8.3.13-002" "REQ-38133-8.3.13-003" "REQ-38133-8.3.13-004"
  "REQ-38133-8.3.13-005"]
def multiConditionsPucch (c : MultiContext) : Bool := multiConditions c

@[req "REQ-38133-8.3.9-001" "REQ-38133-8.3.9-002" "REQ-38133-8.3.9-003"
  "REQ-38133-8.3.9-004"]
def multiConditionsDirect (c : MultiContext) : Bool := multiConditions c

/-- The two cell group case of NR-DC: one command per cell group and per-FR gap support. -/
@[req "REQ-38133-8.3.7-007" "REQ-38133-8.3.7-008" "REQ-38133-8.3.7-009"
  "REQ-38133-8.3.7-010"]
def twoCgConditions (commandsPerCg : Nat) (perFrGap covered : Bool) : Bool :=
  commandsPerCg == 1 && perFrGap && covered

@[req "REQ-38133-8.3.22-007" "REQ-38133-8.3.22-008" "REQ-38133-8.3.22-009"
  "REQ-38133-8.3.22-010"]
def twoCgConditionsOdSsb (commandsPerCg : Nat) (perFrGap covered : Bool) : Bool :=
  twoCgConditions commandsPerCg perFrGap covered

@[req "REQ-38133-8.3.9-005" "REQ-38133-8.3.9-006" "REQ-38133-8.3.9-007"]
def twoCgConditionsDirect (commandsPerCg : Nat) (perFrGap : Bool) : Bool :=
  commandsPerCg == 1 && perFrGap

@[req "REQ-38133-8.3.10-001" "REQ-38133-8.3.10-002" "REQ-38133-8.3.10-003"
  "REQ-38133-8.3.10-004"]
def directWithoutOtherChange (furtherReconfiguration otherSCellChange eutraChange : Bool) :
    Bool :=
  !furtherReconfiguration && !otherSCellChange && !eutraChange

/-- All SCells to be activated are unknown on one band with nothing known next to them, and
valid L3 results are reported. -/
structure L3Context where
  allUnknownSameBand : Bool
  noNeighbourOnBand : Bool
  validL3Results : Bool

@[req "REQ-38133-8.3.18-006" "REQ-38133-8.3.18-007" "REQ-38133-8.3.18-008"]
def l3Conditions (c : L3Context) : Bool :=
  c.allUnknownSameBand && c.noNeighbourOnBand && c.validL3Results

@[req "REQ-38133-8.3.18-012" "REQ-38133-8.3.18-013" "REQ-38133-8.3.18-014"]
def l3ConditionsTwoCg (c : L3Context) : Bool := l3Conditions c

@[req "REQ-38133-8.3.18-002" "REQ-38133-8.3.18-003" "REQ-38133-8.3.18-004"
  "REQ-38133-8.3.18-005"]
def l3CommandConditions (c : MultiContext) : Bool := multiConditions c

@[req "REQ-38133-8.3.18-009" "REQ-38133-8.3.18-010" "REQ-38133-8.3.18-011"]
def l3TwoCgConditions (commandsPerCg : Nat) (perFrGap : Bool) : Bool :=
  twoCgConditionsDirect commandsPerCg perFrGap

/-- With an unknown PUCCH SCell, every SCell of the secondary PUCCH group is unknown. -/
@[req "REQ-38133-8.3.13-007"]
def sCellTreatedAsKnown (pucchSCellKnown sCellKnown : Bool) : Bool :=
  pucchSCellKnown && sCellKnown

theorem unknown_pucch_group (k : Bool) : sCellTreatedAsKnown false k = false := rfl

/-! ## Activation deadlines -/

/-- Slot `n + (T_HARQ + T_activation_time + T_CSI_Reporting) / NR slot length`. -/
@[req "REQ-38133-8.3.2-006" "REQ-38133-8.3.2A-003" "REQ-38133-8.3.16-004"
  "REQ-38133-8.3.17-004"]
def activationDeadline (n tHarq mu activationMs csiMs : Nat) : Nat :=
  n + tHarq + slots mu (activationMs + csiMs)

@[req "REQ-38133-8.3.19-004" "REQ-38133-8.3.7-012" "REQ-38133-8.3.22-012"
  "REQ-38133-8.3.18-015"]
def activationDeadlineMulti (n tHarq mu activationMs csiMs : Nat) : Nat :=
  activationDeadline n tHarq mu activationMs csiMs

theorem activation_after_command (n tHarq mu a c : Nat) :
    n + tHarq ≤ activationDeadline n tHarq mu a c := by
  unfold activationDeadline; omega

@[req "REQ-38133-8.3.19-003"]
def activationSsb (odSsbTransmitted : List Nat) : List Nat := odSsbTransmitted

/-- Actions other than CSI reporting are applied at their first opportunity. -/
@[req "REQ-38133-8.3.2-008" "REQ-38133-8.3.16-005" "REQ-38133-8.3.17-005"
  "REQ-38133-8.3.19-005"]
def otherActionSlot (firstOpportunity : Nat) : Nat := firstOpportunity

@[req "REQ-38133-8.3.4-013" "REQ-38133-8.3.5-008" "REQ-38133-8.3.9-015"
  "REQ-38133-8.3.10-015"]
def otherActionSlotDirect (firstOpportunity : Nat) : Nat := otherActionSlot firstOpportunity

@[req "REQ-38133-8.3.21-007"]
def otherActionSlotOdSsb (firstOpportunity : Nat) : Nat := otherActionSlot firstOpportunity

@[req "REQ-38133-8.3.13-008"]
def pucchSCellDeadline (n totalPucchSlots : Nat) : Nat := n + totalPucchSlots

@[req "REQ-38133-8.3.13-009"]
def otherSCellDeadline (n totalOtherSlots : Nat) : Nat := n + totalOtherSlots

/-- The RS of an SSB-less SCell is QCL with the SSB of the inter-band reference serving cell. -/
@[req "REQ-38133-8.3.2-007"]
def ssbLessQclOk (qclSource referenceServing : Nat) : Bool := qclSource == referenceServing

/-! ## PUCCH SCell -/

/-- With a valid TA: activation time, then the longer of the CSI chain and three path loss
reference periods, then CSI reporting. -/
@[req "REQ-38133-8.3.12-002"]
def pucchDeadlineValidTa (n tHarq mu act first proc plRs csi : Nat) : Nat :=
  n + tHarq + slots mu (act + max (first + proc) (3 * plRs) + csi)

@[req "REQ-38133-8.3.12-003"]
def pucchDeadlinesNoTa (n tHarq mu activationMs delayMs : Nat) : Nat × Nat :=
  (n + tHarq + slots mu activationMs, n + tHarq + slots mu delayMs)

/-- The delay holds with a known path loss RS, no RA collision and no SRS switching. -/
@[req "REQ-38133-8.3.12-004" "REQ-38133-8.3.12-005" "REQ-38133-8.3.12-006"
  "REQ-38133-8.3.12-007"]
def pucchDelayApplies (plRsKnown raInterrupted srsSwitching : Bool) : Bool :=
  plRsKnown && !raInterrupted && !srsSwitching

@[req "REQ-38133-8.3.13-014"]
def pucchMultiDelayApplies (plRsKnown : Bool) : Bool := plRsKnown

/-- PRACH on the PUCCH SCell takes priority over other uplink when the UE cannot send both. -/
@[req "REQ-38133-8.3.12-008" "REQ-38133-8.3.13-011" "REQ-38133-8.3.13-012"]
def mayDropOtherUplink (parallelCapable overlapping : Bool) : Bool :=
  !parallelCapable && overlapping

@[req "REQ-38133-8.3.23-004"]
def odSsbPucchUsesClause812 (commandsTogether : Bool) : Bool := commandsTogether

/-! ## Longer delays -/

@[req "REQ-38133-8.3.13-013" "REQ-38133-8.3.7-017" "REQ-38133-8.3.18-018"
  "REQ-38133-8.3.22-017"]
def longerForInterruptions (multipleInterruptions : Bool) : Bool := multipleInterruptions

@[req "REQ-38133-8.3.7-016" "REQ-38133-8.3.18-017" "REQ-38133-8.3.22-016"]
def mayNeedMoreInterruptions (conditionsMet : Bool) : Bool := conditionsMet

@[req "REQ-38133-8.3.7-013" "REQ-38133-8.3.22-013" "REQ-38133-8.3.7-014"
  "REQ-38133-8.3.22-014"]
def longerForHalfFrame (ssbInSameHalfFrame : Bool) : Bool := !ssbInSameHalfFrame

/-! ## Reporting while activating -/

/-- What the UE reports on an SCell that is being activated. -/
inductive Report | outOfRange | lowestL1Rsrp | actual
  deriving DecidableEq, Repr

/-- Out of range from the start of the activation until it completes. -/
@[req "REQ-38133-8.3.2-011" "REQ-38133-8.3.7-015" "REQ-38133-8.3.17-009"
  "REQ-38133-8.3.18-016"]
def cqiReport (slot start done : Nat) : Report :=
  if start ≤ slot ∧ slot < done then .outOfRange else .actual

@[req "REQ-38133-8.3.19-008" "REQ-38133-8.3.22-015"]
def cqiReportOdSsb (slot start done : Nat) : Report := cqiReport slot start done

/-- From `n + T_HARQ + 3 ms`, after a CSI-RS occasion, still out of range until done. -/
@[req "REQ-38133-8.3.7-018" "REQ-38133-8.3.13-010" "REQ-38133-8.3.16-009"
  "REQ-38133-8.3.18-019"]
def cqiReportAfterCsiRs (slot n tHarq mu done : Nat) : Report :=
  cqiReport slot (n + tHarq + slots mu 3) done

@[req "REQ-38133-8.3.22-018"]
def cqiReportAfterCsiRsOdSsb (slot n tHarq mu done : Nat) : Report :=
  cqiReportAfterCsiRs slot n tHarq mu done

/-- Lowest L1 SS-RSRP range until a first L1-RSRP measurement is complete. -/
@[req "REQ-38133-8.3.2-012" "REQ-38133-8.3.7-019" "REQ-38133-8.3.13-015"
  "REQ-38133-8.3.17-010"]
def l1Report (slot start measured : Nat) : Report :=
  if start ≤ slot ∧ slot < measured then .lowestL1Rsrp else .actual

@[req "REQ-38133-8.3.18-020" "REQ-38133-8.3.19-009" "REQ-38133-8.3.22-019"]
def l1ReportLater (slot start measured : Nat) : Report := l1Report slot start measured

/-- Direct activation reports CQI index 0 until it completes. -/
@[req "REQ-38133-8.3.4-020" "REQ-38133-8.3.9-023" "REQ-38133-8.3.21-013"]
def cqiReportDirect (slot n rrcSlots done : Nat) : Report :=
  cqiReport slot (n + rrcSlots) done

@[req "REQ-38133-8.3.5-014" "REQ-38133-8.3.10-022"]
def cqiReportDirectPcell (slot n rrcSlots done : Nat) : Report :=
  cqiReportDirect slot n rrcSlots done

/-! ## Deactivation -/

/-- `n + (T_HARQ + 3 ms) / NR slot length`. -/
@[req "REQ-38133-8.3.3-002" "REQ-38133-8.3.14-002" "REQ-38133-8.3.20-002"
  "REQ-38133-8.3.25-002"]
def deactivationDeadline (n tHarq mu : Nat) : Nat := n + tHarq + slots mu 3

@[req "REQ-38133-8.3.8-002" "REQ-38133-8.3.15-002" "REQ-38133-8.3.23-002"]
def multiDeactivationDeadline (n tHarq mu : Nat) : Nat := deactivationDeadline n tHarq mu

/-- Deactivation on `sCellDeactivationTimer` expiry. -/
@[req "REQ-38133-8.3.3-005" "REQ-38133-8.3.20-004"]
def timerDeactivationDeadline (n mu : Nat) : Nat := n + slots mu 3

theorem timer_deadline_le (n tHarq mu : Nat) :
    timerDeactivationDeadline n mu ≤ deactivationDeadline n tHarq mu := by
  unfold timerDeactivationDeadline deactivationDeadline; omega

/-! ## Low band switching pattern (`LowBandCA-Switching-r19`) -/

/-- `T_LBCA` = 1 ms of UE processing. -/
def tLbcaMs : Nat := 1

/-- The switching pattern is activated or deactivated at
`n + (T_HARQ + 3 ms + T_LBCA) / slot`. -/
@[req "REQ-38133-8.3.2-002" "REQ-38133-8.3.3-003"]
def switchingPatternSlot (n tHarq mu : Nat) : Nat := n + tHarq + slots mu (3 + tLbcaMs)

/-- The last slot by which the UE is on the SDL SCell: just before the planned slot if that
one is already an on-duration, otherwise just before the first on-duration. -/
def sdlSwitchBy (planned firstOnSlot : Nat) (plannedIsOn : Bool) : Nat :=
  if plannedIsOn then planned - 1 else firstOnSlot - 1

@[req "REQ-38133-8.3.2-003" "REQ-38133-8.3.2-004"]
def sdlSwitchByMac (n tHarq firstOnSlot : Nat) (onAtPlanned : Bool) : Nat :=
  sdlSwitchBy (n + tHarq + 6) firstOnSlot onAtPlanned

@[req "REQ-38133-8.3.4-002"]
def directSwitchingPatternSlot (n rrcSlots : Nat) : Nat := n + rrcSlots

@[req "REQ-38133-8.3.4-003" "REQ-38133-8.3.4-004"]
def sdlSwitchByDirect (n rrcSlots firstOnSlot : Nat) (onAtPlanned : Bool) : Nat :=
  sdlSwitchBy (n + rrcSlots + 2) firstOnSlot onAtPlanned

/-- Back on the PCell after timer expiry; `gap` is `gapDurationSCelltoPCell-r19`. -/
@[req "REQ-38133-8.3.3-007"]
def switchToPCellBy (n mu gap : Nat) : Nat := n + slots mu 3 + (gap + 3 + 13) / 14

/-! ## Interruption windows -/

/-- The first and last slot at which an interruption window may start. -/
structure Window where
  earliest : Nat
  latest : Nat

def Window.allows (w : Window) (slot : Nat) : Bool := decide (w.earliest ≤ slot ∧ slot ≤ w.latest)

/-- Activation by MAC CE: from `n + 1 + T_HARQ` to `n + 1 + T_HARQ + 3 ms + T_X`. -/
@[req "REQ-38133-8.3.2-009" "REQ-38133-8.3.16-006" "REQ-38133-8.3.17-006"
  "REQ-38133-8.3.19-006"]
def activationWindow (n tHarq mu tXMs : Nat) : Window :=
  ⟨n + 1 + tHarq, n + 1 + tHarq + slots mu (3 + tXMs)⟩

@[req "REQ-38133-8.3.3-004" "REQ-38133-8.3.14-003" "REQ-38133-8.3.20-003"
  "REQ-38133-8.3.25-003"]
def deactivationWindow (n tHarq mu : Nat) : Window := ⟨n + 1 + tHarq, n + 1 + tHarq + slots mu 3⟩

@[req "REQ-38133-8.3.3-006" "REQ-38133-8.3.20-005"]
def timerDeactivationWindow (n mu : Nat) : Window := ⟨n + 1, n + 1 + slots mu 3⟩

/-- Direct activation of one or several SCells: from `n + 1` (`n + 1 + T_HARQ` for several)
to `n + 1 + T_RRC + T_1 + T_X`. -/
@[req "REQ-38133-8.3.4-015" "REQ-38133-8.3.21-009"]
def directWindow (n mu rrcMs t1Ms tXMs : Nat) : Window :=
  ⟨n + 1, n + 1 + slots mu (rrcMs + t1Ms + tXMs)⟩

@[req "REQ-38133-8.3.9-017"]
def directMultiWindow (n tHarq mu rrcMs t1Ms tXMs : Nat) : Window :=
  ⟨n + 1 + tHarq, n + 1 + slots mu (rrcMs + t1Ms + tXMs)⟩

/-- Direct activation with PCell change: the window of clause 8.3.5 and 8.3.10. -/
@[req "REQ-38133-8.3.5-010" "REQ-38133-8.3.10-017"]
def handoverWindow (n mu rrcMs interruptMs t2Ms t3Ms tXMs : Nat) : Window :=
  ⟨n + 1 + slots mu (rrcMs + interruptMs + t2Ms + t3Ms),
    n + 1 + slots mu (rrcMs + interruptMs + t2Ms + t3Ms + tXMs)⟩

/-- Window interruptions are allowed (with the lengths of clause 8.2). -/
@[req "REQ-38133-8.3.4-014" "REQ-38133-8.3.5-009" "REQ-38133-8.3.9-016"
  "REQ-38133-8.3.10-016"]
def mayInterruptInWindow (w : Window) (slot : Nat) : Bool := w.allows slot

@[req "REQ-38133-8.3.21-008"]
def mayInterruptInWindowOdSsb (w : Window) (slot : Nat) : Bool := mayInterruptInWindow w slot

/-- The window length may differ per victim cell and band relation. -/
@[req "REQ-38133-8.3.2-010" "REQ-38133-8.3.3-008" "REQ-38133-8.3.14-004"
  "REQ-38133-8.3.16-008"]
def windowLength (perVictim : Nat → Nat) (victim : Nat) : Nat := perVictim victim

@[req "REQ-38133-8.3.17-008" "REQ-38133-8.3.19-007" "REQ-38133-8.3.20-006"
  "REQ-38133-8.3.25-004"]
def windowLengthLater (perVictim : Nat → Nat) (victim : Nat) : Nat :=
  windowLength perVictim victim

@[req "REQ-38133-8.3.4-019" "REQ-38133-8.3.9-022" "REQ-38133-8.3.21-012"]
def windowLengthDirect (perVictim : Nat → Nat) (victim : Nat) : Nat :=
  windowLength perVictim victim

/-! ## The term `T_X` -/

/-- Which component the activation time includes. -/
inductive Includes
  | nothingBeyond3Ms
  | firstSsb (t : Nat)
  | firstSsbMax (t : Nat)
  | firstSsbMaxMultiple (t : Nat)
  | fineTimingOnly (uncertaintyMac fineTiming : Nat)
  | firstTrs (t : Nat)
  | firstAtrs (t : Nat)

/-- `T_X` of each scenario. -/
def tX : Includes → Nat
  | .nothingBeyond3Ms => 0
  | .firstSsb t => t
  | .firstSsbMax t => t
  | .firstSsbMaxMultiple t => t
  | .fineTimingOnly u f => u + f
  | .firstTrs t => t
  | .firstAtrs t => t

@[req "REQ-38133-8.3.2-013" "REQ-38133-8.3.2-014" "REQ-38133-8.3.2-015"
  "REQ-38133-8.3.2-016"]
def tXActivation (i : Includes) : Nat := tX i

@[req "REQ-38133-8.3.2-017" "REQ-38133-8.3.2-018" "REQ-38133-8.3.16-007"
  "REQ-38133-8.3.17-007"]
def tXReferenceSignals (i : Includes) : Nat := tX i

@[req "REQ-38133-8.3.19-010" "REQ-38133-8.3.19-011" "REQ-38133-8.3.19-012"]
def tXOdSsb (i : Includes) : Nat := tX i

@[req "REQ-38133-8.3.4-016" "REQ-38133-8.3.4-017" "REQ-38133-8.3.4-018"]
def tXDirect (i : Includes) : Nat := tX i

@[req "REQ-38133-8.3.5-011" "REQ-38133-8.3.5-012" "REQ-38133-8.3.5-013"]
def tXDirectHandover (i : Includes) : Nat := tX i

@[req "REQ-38133-8.3.9-018" "REQ-38133-8.3.9-019" "REQ-38133-8.3.9-020"
  "REQ-38133-8.3.9-021"]
def tXDirectMultiple (i : Includes) : Nat := tX i

@[req "REQ-38133-8.3.10-018" "REQ-38133-8.3.10-019" "REQ-38133-8.3.10-020"
  "REQ-38133-8.3.10-021"]
def tXDirectHandoverMultiple (i : Includes) : Nat := tX i

@[req "REQ-38133-8.3.21-010" "REQ-38133-8.3.21-011"]
def tXDirectOdSsb (i : Includes) : Nat := tX i

/-! ## Direct activation at RRC reconfiguration -/

/-- `N_direct`: the leading terms (`T_RRC + T_1`, or
`T_RRC + T_interrupt + T_2 + T_3`), then activation and CSI reporting; 3 ms less when no TCI
state is indicated within the activation time, `T_HARQ` more otherwise. -/
def nDirectMs (leading tHarq activation csi : Nat) (tciIndicated : Bool) : Nat :=
  if tciIndicated then leading + tHarq + activation + csi else leading + activation + csi - 3

@[req "REQ-38133-8.3.4-007"]
def directDeadline (n mu rrc t1 tHarq act csi : Nat) (tci : Bool) : Nat :=
  n + slots mu (nDirectMs (rrc + t1) tHarq act csi tci)

@[req "REQ-38133-8.3.5-002"]
def directHandoverDeadline (n mu rrc int t2 t3 tHarq act csi : Nat) (tci : Bool) : Nat :=
  n + slots mu (nDirectMs (rrc + int + t2 + t3) tHarq act csi tci)

@[req "REQ-38133-8.3.9-010"]
def directMultiDeadline (n mu rrc t1 tHarq act csi : Nat) (tci : Bool) : Nat :=
  directDeadline n mu rrc t1 tHarq act csi tci

@[req "REQ-38133-8.3.10-006" "REQ-38133-8.3.10-007" "REQ-38133-8.3.10-008"]
def directHandoverMultiDeadline (lastPdschSlot mu rrc int t2 t3 tHarq act csi : Nat)
    (tci : Bool) : Nat :=
  directHandoverDeadline lastPdschSlot mu rrc int t2 t3 tHarq act csi tci

@[req "REQ-38133-8.3.21-004"]
def directOdSsbDeadline (n mu rrc t1 tHarq act csi : Nat) (tci : Bool) : Nat :=
  directDeadline n mu rrc t1 tHarq act csi tci

/-- The SCell is activated when the RRC reconfiguration completes within its delay. -/
@[req "REQ-38133-8.3.4-006" "REQ-38133-8.3.5-001" "REQ-38133-8.3.9-009"
  "REQ-38133-8.3.10-005"]
def configuredActivated (rrcCompletedInTime : Bool) : Bool := rrcCompletedInTime

@[req "REQ-38133-8.3.21-003"]
def configuredActivatedOdSsb (rrcCompletedInTime : Bool) : Bool :=
  configuredActivated rrcCompletedInTime

@[req "REQ-38133-8.3.4-001" "REQ-38133-8.3.21-001"]
def directMayBeLonger (withPSCellAdditionOrChange : Bool) : Bool := withPSCellAdditionOrChange

/-- TCI state given in the same message counts as received with the activation command. -/
@[req "REQ-38133-8.3.4-005" "REQ-38133-8.3.21-002"]
def tciReceivedWithActivation (tciInReconfiguration : Bool) : Bool := tciInReconfiguration

/-- Clauses whose definitions direct activation reuses. -/
@[req "REQ-38133-8.3.4-008" "REQ-38133-8.3.5-003" "REQ-38133-8.3.21-005"]
def activationTimeClause : String := "8.3.2"

@[req "REQ-38133-8.3.9-011" "REQ-38133-8.3.9-012" "REQ-38133-8.3.10-011"
  "REQ-38133-8.3.10-012"]
def multiActivationTimeClause : String := "8.3.7"

/-- `T_RRC_Process`, `T_interrupt`, `T_2` and `T_3` come from clause 8.3.5, `T_HARQ` from
TS 38.213. -/
@[req "REQ-38133-8.3.10-009" "REQ-38133-8.3.10-010"]
def handoverTermsClause : String := "8.3.5"

@[req "REQ-38133-8.3.5-015" "REQ-38133-8.3.10-023"]
def inheritedClause (multiple : Bool) : String := if multiple then "8.3.9" else "8.3.4"

/-- The first complete SSB burst ends after the RRC terms have elapsed. -/
def firstSsbAfter (burstEnds : List Nat) (threshold : Nat) : Option Nat :=
  burstEnds.find? (fun e => decide (threshold < e))

@[req "REQ-38133-8.3.4-009" "REQ-38133-8.3.4-010" "REQ-38133-8.3.21-006"]
def firstSsbDirect (burstEnds : List Nat) (n mu rrcMs t1Ms : Nat) : Option Nat :=
  firstSsbAfter burstEnds (n + slots mu (rrcMs + t1Ms))

@[req "REQ-38133-8.3.5-004" "REQ-38133-8.3.5-005"]
def firstSsbHandover (burstEnds : List Nat) (n mu rrcMs interruptMs t2Ms t3Ms : Nat) :
    Option Nat :=
  firstSsbAfter burstEnds (n + slots mu (rrcMs + interruptMs + t2Ms + t3Ms))

/-- `T_FirstSSB_MAX`: in FR1 intra-band and in FR2 all cells send SSB in the same slot; in FR1
inter-band the SCell being activated does. -/
@[req "REQ-38133-8.3.4-011" "REQ-38133-8.3.4-012" "REQ-38133-8.3.5-006"
  "REQ-38133-8.3.5-007"]
def occasionOk (fr2 intraBand allCellsInSlot activatedCellInSlot : Bool) : Bool :=
  if fr2 || intraBand then allCellsInSlot else activatedCellInSlot

@[req "REQ-38133-8.3.9-013" "REQ-38133-8.3.9-014" "REQ-38133-8.3.10-013"
  "REQ-38133-8.3.10-014"]
def occasionOkMultiple (fr2 intraBand allCellsInSlot activatedCellsInSlot : Bool) : Bool :=
  occasionOk fr2 intraBand allCellsInSlot activatedCellsInSlot

/-! ## OD-SSB for unknown SCells (clause 8.3.26) -/

@[req "REQ-38133-8.3.26-003" "REQ-38133-8.3.26-004" "REQ-38133-8.3.26-005"
  "REQ-38133-8.3.26-006"]
def odSsbSubstitutions : List (String × String) :=
  [("T_FineTiming", "T_FineTiming,OD-SSB"), ("T_SSB", "T_rs,OD-SSB"),
    ("T_SMTC", "T_rs,OD-SSB")]

@[req "REQ-38133-8.3.26-007"]
def ssbPositions (provided : Option Nat) (serving : Nat) : Nat := provided.getD serving

example : activationDeadline 0 4 1 3 2 = 14 := by decide
example : deactivationDeadline 0 4 0 = 7 := by decide
example : (activationWindow 10 4 1 0).allows 15 = true := by decide
example : (activationWindow 10 4 1 0).allows 30 = false := by decide

end FiveGLean.TS38133.SCellActivation
