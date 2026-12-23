/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38133.SCellActivation

/-!
# TS 38.133 clauses 8.2D, 8.3A, 8.3D and 8.4

Interruptions of air-to-ground (ATG) UEs, SCell activation with CCA and for ATG, and the
configuration of an NR uplink carrier. The deadlines and windows are those of clause 8.3.
-/

namespace FiveGLean.TS38133.SCellVariants

open SCellActivation Interruptions

/-! ## ATG interruptions (clause 8.2D) -/

@[req "REQ-38133-8.2D.1.1-001"]
def atgMayInterruptNow (duringSignalling : Bool) : Bool := mayInterruptNow duringSignalling

@[req "REQ-38133-8.2D.1.2.10-001"]
def atgMayPerformAntennaSwitch (collidesPriorityUl collidesMeasurement : Bool) : Bool :=
  mayPerformAntennaSwitch collidesPriorityUl collidesMeasurement

/-- Tables 8.2D.1.2.2-1 and 8.2D.1.2.2-2: activation or deactivation, in slots (`µ` 0 or 1).
`smtcSubframes` is the longest SMTC duration; it only matters intra-band. -/
def atgActivationLimit (intraBand : Bool) (mu smtcSubframes : Nat) : Option Nat :=
  if mu ≤ 1 then some (if intraBand then 1 + smtcSubframes * 2 ^ mu else 1) else none

/-- Table 8.2D.1.2.3-1: measurement on a deactivated contiguous SCell. -/
def atgMeasurementLimit (mu smtcSubframes : Nat) : Option Nat :=
  if mu ≤ 1 then some (2 + smtcSubframes * 2 ^ mu) else none

@[req "REQ-38133-8.2D.1.2.3-001" "REQ-38133-8.2D.1.2.3-002"]
def atgSccMeasurementOk (contiguousSameBand : Bool) (mu smtcSubframes observed : Nat) : Bool :=
  within (if contiguousSameBand then atgMeasurementLimit mu smtcSubframes
    else atgActivationLimit false mu smtcSubframes) observed

@[req "REQ-38133-8.2D.1.2.5.1-001"]
def atgDormancyInTime (start switchingDelay : Nat) : Bool :=
  dormancyInterruptionInTime start switchingDelay

@[req "REQ-38133-8.2D.1.2.6-001"]
def atgAppliesFastActivation (aperiodicCsiRs : Bool) (scells : Nat) : Bool :=
  appliesFastActivation aperiodicCsiRs scells

/-! ## SCell activation with CCA (clause 8.3A) -/

@[req "REQ-38133-8.3A.1-001" "REQ-38133-8.3A.1-002"]
def ccaApplies (d : Deployment) : Bool := d == .enDc || d == .saCa

@[req "REQ-38133-8.3A.2-001" "REQ-38133-8.3A.3-001"]
def ccaAppliesSingle (configured changed : Nat) : Bool := appliesSingleActivation configured changed

@[req "REQ-38133-8.3A.2-002"]
def ccaDelayDependsOnConditions (measCycleLong known : Bool) : Bool × Bool :=
  (measCycleLong, known)

/-- `T_HARQ`, extended to the successful feedback opportunity when UL CCA fails. -/
@[req "REQ-38133-8.3A.2-004" "REQ-38133-8.3A.2-005"]
def effectiveTHarq (tHarq successfulFeedbackOffset : Nat) : Nat :=
  max tHarq successfulFeedbackOffset

@[req "REQ-38133-8.3A.2-003" "REQ-38133-8.3A.2-006"]
def ccaActivationDeadline (n tHarq mu activationMs csiMs : Nat) : Nat :=
  activationDeadline n tHarq mu activationMs csiMs

/-- FR1, measurement period of at most 2400 ms. -/
@[req "REQ-38133-8.3A.2-007"]
def tActKnownShort (firstSsb l1 trs : Nat) : Nat := firstSsb + l1 * trs + 5

/-- FR1, measurement period above 2400 ms. -/
@[req "REQ-38133-8.3A.2-008"]
def tActKnownLong (firstSsbMax l21 l22 smtcMax trs : Nat) : Nat :=
  firstSsbMax + l21 * smtcMax + (1 + l22) * trs + 5

/-- FR1, unknown SCell. -/
@[req "REQ-38133-8.3A.2-009"]
def tActUnknown (firstSsbMax l31 l32 smtcMax trs : Nat) : Nat :=
  firstSsbMax + (1 + l31) * smtcMax + (2 + l32) * trs + 5

@[req "REQ-38133-8.3A.2-010"]
def fr22QclOk (qclTypeDWithActiveServing : Bool) : Bool := qclTypeDWithActiveServing

/-- FR2-2: both uncertainties vanish when all three commands arrive together. -/
@[req "REQ-38133-8.3A.2-011"]
def tActFr22SemiPersistent (uMac fine uSp : Nat) : Nat := 3 + max (uMac + fine + 2) uSp

@[req "REQ-38133-8.3A.2-012"]
def tActFr22Periodic (uMac fine uRrc rrcDelay tHarq : Nat) : Nat :=
  max (uMac + 5 + fine) (uRrc + rrcDelay - tHarq)

/-- The L1-RSRP terms of the unknown FR2-2 SCell. -/
structure L1RsrpTerms where
  measure : Nat
  report : Nat

@[req "REQ-38133-8.3A.2-013"]
def tActFr22UnknownSp (firstSsbMax nl41 nl42 smtcMax trs : Nat) (l1 : L1RsrpTerms)
    (tHarq uMac fine uSp : Nat) : Nat :=
  6 + firstSsbMax + (23 + nl41) * smtcMax + (12 + nl42) * trs + l1.measure + l1.report +
    tHarq + max (uMac + fine + 2) uSp

@[req "REQ-38133-8.3A.2-014"]
def tActFr22UnknownPeriodic (firstSsbMax nl51 nl52 smtcMax trs : Nat) (l1 : L1RsrpTerms)
    (tHarq uMac fine uRrc rrcDelay : Nat) : Nat :=
  3 + firstSsbMax + (23 + nl51) * smtcMax + (12 + nl52) * trs + l1.measure + l1.report +
    max (tHarq + uMac + 5 + fine) (uRrc + rrcDelay)

theorem tActUnknown_ge_known (s l a b c : Nat) : tActKnownShort s 0 c ≤ tActUnknown s l a b c := by
  unfold tActKnownShort tActUnknown; omega

@[req "REQ-38133-8.3A.2-015"]
def csiReportSlot (firstUplinkOpportunity : Nat) : Nat := firstUplinkOpportunity

/-- Exceeding a maximum number of missed occasions aborts the activation. -/
@[req "REQ-38133-8.3A.2-016"]
def abandonActivation (missed maxMissed : Nat) : Bool := decide (maxMissed < missed)

@[req "REQ-38133-8.3A.2-017"]
def ccaOtherActionSlot (firstOpportunity : Nat) : Nat := otherActionSlot firstOpportunity

/-- Intra-band and inter-band CA use the same window bounds with their own `T_X`. -/
@[req "REQ-38133-8.3A.2-018" "REQ-38133-8.3A.2-022"]
def ccaActivationWindow (n tHarq mu tXMs : Nat) : Window := activationWindow n tHarq mu tXMs

@[req "REQ-38133-8.3A.2-019" "REQ-38133-8.3A.2-023"]
def ccaTxKnownShort (firstSsb : Nat) : Nat := tX (.firstSsb firstSsb)

@[req "REQ-38133-8.3A.2-020" "REQ-38133-8.3A.2-021"]
def ccaTxLong (firstSsbMax l smtcMax : Nat) : Nat := tX (.firstSsbMax (firstSsbMax + l * smtcMax))

@[req "REQ-38133-8.3A.2-024"]
def mayDegradeVictims (l31 : Nat) : Bool := decide (0 < l31)

@[req "REQ-38133-8.3A.2-025" "REQ-38133-8.3A.3-006"]
def ccaWindowLength (perVictim : Nat → Nat) (victim : Nat) : Nat := windowLength perVictim victim

@[req "REQ-38133-8.3A.2-026"]
def ccaCqiReport (slot n tHarq mu done : Nat) : Report :=
  cqiReportAfterCsiRs slot n tHarq mu done

@[req "REQ-38133-8.3A.2-027"]
def ccaL1Report (slot start measured : Nat) : Report := l1Report slot start measured

@[req "REQ-38133-8.3A.3-002"]
def ccaDeactivationDeadline (n tHarq mu : Nat) : Nat := deactivationDeadline n tHarq mu

@[req "REQ-38133-8.3A.3-004"]
def ccaTimerDeadline (n mu : Nat) : Nat := timerDeactivationDeadline n mu

@[req "REQ-38133-8.3A.3-003"]
def ccaDeactivationWindow (n tHarq mu : Nat) : Window := deactivationWindow n tHarq mu

@[req "REQ-38133-8.3A.3-005"]
def ccaTimerWindow (n mu : Nat) : Window := timerDeactivationWindow n mu

/-! ## SCell activation of ATG UEs (clause 8.3D) -/

@[req "REQ-38133-8.3D.1-001"]
def atgApplies (d : Deployment) : Bool := d == .saCa

@[req "REQ-38133-8.3D.2-001" "REQ-38133-8.3D.3-001" "REQ-38133-8.3D.7-001"
  "REQ-38133-8.3D.8-002"]
def atgAppliesSingle (configured changed : Nat) : Bool := appliesSingleActivation configured changed

@[req "REQ-38133-8.3D.2-002" "REQ-38133-8.3D.7-003" "REQ-38133-8.3D.8-003"]
def atgDelayDependsOnConditions (known contiguous ssbAvailable : Bool) : Bool × Bool × Bool :=
  delayDependsOnConditions known contiguous ssbAvailable

@[req "REQ-38133-8.3D.7-002"]
def atgAppliesAperiodicCsiRs (provided : Bool) : Bool := appliesAperiodicCsiRs provided

@[req "REQ-38133-8.3D.8-001"]
def atgAppliesL3 (supportsL3 reportConfigured validResults : Bool) : Bool :=
  appliesL3UnknownCell supportsL3 reportConfigured validResults

@[req "REQ-38133-8.3D.2-003" "REQ-38133-8.3D.7-004" "REQ-38133-8.3D.8-004"]
def atgActivationDeadline (n tHarq mu activationMs csiMs : Nat) : Nat :=
  activationDeadline n tHarq mu activationMs csiMs

@[req "REQ-38133-8.3D.2-004"]
def atgSsbLessQclOk (qclSource referenceServing : Nat) : Bool :=
  ssbLessQclOk qclSource referenceServing

@[req "REQ-38133-8.3D.2-005" "REQ-38133-8.3D.7-005" "REQ-38133-8.3D.8-005"]
def atgOtherActionSlot (firstOpportunity : Nat) : Nat := otherActionSlot firstOpportunity

@[req "REQ-38133-8.3D.4-008" "REQ-38133-8.3D.5-007"]
def atgOtherActionSlotDirect (firstOpportunity : Nat) : Nat := otherActionSlot firstOpportunity

@[req "REQ-38133-8.3D.2-006" "REQ-38133-8.3D.7-006" "REQ-38133-8.3D.8-006"]
def atgActivationWindow (n tHarq mu tXMs : Nat) : Window := activationWindow n tHarq mu tXMs

@[req "REQ-38133-8.3D.3-002"]
def atgDeactivationDeadline (n tHarq mu : Nat) : Nat := deactivationDeadline n tHarq mu

@[req "REQ-38133-8.3D.3-004"]
def atgTimerDeadline (n mu : Nat) : Nat := timerDeactivationDeadline n mu

@[req "REQ-38133-8.3D.3-003"]
def atgDeactivationWindow (n tHarq mu : Nat) : Window := deactivationWindow n tHarq mu

@[req "REQ-38133-8.3D.3-005"]
def atgTimerWindow (n mu : Nat) : Window := timerDeactivationWindow n mu

@[req "REQ-38133-8.3D.2-007" "REQ-38133-8.3D.3-006" "REQ-38133-8.3D.4-014"
  "REQ-38133-8.3D.7-008"]
def atgWindowLength (perVictim : Nat → Nat) (victim : Nat) : Nat := windowLength perVictim victim

@[req "REQ-38133-8.3D.8-008"]
def atgWindowLengthL3 (perVictim : Nat → Nat) (victim : Nat) : Nat :=
  windowLength perVictim victim

@[req "REQ-38133-8.3D.2-008" "REQ-38133-8.3D.8-009"]
def atgCqiReport (slot start done : Nat) : Report := cqiReport slot start done

@[req "REQ-38133-8.3D.7-009"]
def atgCqiReportAfterCsiRs (slot n tHarq mu done : Nat) : Report :=
  cqiReportAfterCsiRs slot n tHarq mu done

@[req "REQ-38133-8.3D.2-009" "REQ-38133-8.3D.8-010"]
def atgL1Report (slot start measured : Nat) : Report := l1Report slot start measured

@[req "REQ-38133-8.3D.2-010" "REQ-38133-8.3D.2-011" "REQ-38133-8.3D.2-012"
  "REQ-38133-8.3D.2-013"]
def atgTx (i : Includes) : Nat := tX i

@[req "REQ-38133-8.3D.2-014" "REQ-38133-8.3D.2-015" "REQ-38133-8.3D.7-007"
  "REQ-38133-8.3D.8-007"]
def atgTxReferenceSignals (i : Includes) : Nat := tX i

@[req "REQ-38133-8.3D.4-011" "REQ-38133-8.3D.4-012" "REQ-38133-8.3D.4-013"]
def atgTxDirect (i : Includes) : Nat := tX i

@[req "REQ-38133-8.3D.5-010" "REQ-38133-8.3D.5-011" "REQ-38133-8.3D.5-012"]
def atgTxDirectHandover (i : Includes) : Nat := tX i

@[req "REQ-38133-8.3D.4-001"]
def atgTciReceivedWithActivation (tciInReconfiguration : Bool) : Bool :=
  tciReceivedWithActivation tciInReconfiguration

@[req "REQ-38133-8.3D.4-002" "REQ-38133-8.3D.5-001"]
def atgConfiguredActivated (rrcCompletedInTime : Bool) : Bool :=
  configuredActivated rrcCompletedInTime

@[req "REQ-38133-8.3D.4-003"]
def atgDirectDeadline (n mu rrc t1 tHarq act csi : Nat) (tci : Bool) : Nat :=
  directDeadline n mu rrc t1 tHarq act csi tci

@[req "REQ-38133-8.3D.5-002"]
def atgDirectHandoverDeadline (n mu rrc int t2 t3 tHarq act csi : Nat) (tci : Bool) : Nat :=
  directHandoverDeadline n mu rrc int t2 t3 tHarq act csi tci

@[req "REQ-38133-8.3D.4-004" "REQ-38133-8.3D.5-003"]
def atgActivationTimeClause : String := "8.3D.2"

@[req "REQ-38133-8.3D.6-001"]
def atgInheritedClause : String := "8.3D.4"

@[req "REQ-38133-8.3D.4-005" "REQ-38133-8.3D.4-006"]
def atgFirstSsbDirect (burstEnds : List Nat) (n mu rrcMs t1Ms : Nat) : Option Nat :=
  firstSsbDirect burstEnds n mu rrcMs t1Ms

@[req "REQ-38133-8.3D.5-004" "REQ-38133-8.3D.5-005"]
def atgFirstSsbHandover (burstEnds : List Nat) (n mu rrcMs interruptMs t2Ms t3Ms : Nat) :
    Option Nat :=
  firstSsbHandover burstEnds n mu rrcMs interruptMs t2Ms t3Ms

@[req "REQ-38133-8.3D.4-007" "REQ-38133-8.3D.5-006"]
def atgOccasionOk (intraBand allCellsInSlot activatedCellInSlot : Bool) : Bool :=
  occasionOk false intraBand allCellsInSlot activatedCellInSlot

@[req "REQ-38133-8.3D.4-009" "REQ-38133-8.3D.5-008"]
def atgMayInterruptInWindow (w : Window) (slot : Nat) : Bool := w.allows slot

@[req "REQ-38133-8.3D.4-010"]
def atgDirectWindow (n mu rrcMs t1Ms tXMs : Nat) : Window := directWindow n mu rrcMs t1Ms tXMs

@[req "REQ-38133-8.3D.5-009"]
def atgHandoverWindow (n mu rrcMs interruptMs t2Ms t3Ms tXMs : Nat) : Window :=
  handoverWindow n mu rrcMs interruptMs t2Ms t3Ms tXMs

@[req "REQ-38133-8.3D.4-015"]
def atgCqiReportDirect (slot n rrcSlots done : Nat) : Report := cqiReportDirect slot n rrcSlots done

@[req "REQ-38133-8.3D.5-013"]
def atgCqiReportDirectHandover (slot n rrcSlots done : Nat) : Report :=
  cqiReportDirect slot n rrcSlots done

/-! ## NR uplink carrier configuration (clause 8.4) -/

/-- The RRC procedure delay of TS 36.331 when the message is carried in E-UTRA RRC, else of
TS 38.331; the UE starts or stops transmitting within it from the end of slot `n`. -/
def ulCarrierDelay (inEutraRrc : Bool) (eutraDelay nrDelay : Nat) : Nat :=
  if inEutraRrc then eutraDelay else nrDelay

@[req "REQ-38133-8.4.2-001"]
def ulConfigReadyBy (endOfSlotN : Nat) (inEutraRrc : Bool) (eutraDelay nrDelay : Nat) : Nat :=
  endOfSlotN + ulCarrierDelay inEutraRrc eutraDelay nrDelay

@[req "REQ-38133-8.4.3-001"]
def ulDeconfigStopBy (endOfSlotN : Nat) (inEutraRrc : Bool) (eutraDelay nrDelay : Nat) : Nat :=
  endOfSlotN + ulCarrierDelay inEutraRrc eutraDelay nrDelay

example : atgSccMeasurementOk true 1 5 12 = true := by decide
example : tActUnknown 20 0 0 20 20 = 85 := by decide

end FiveGLean.TS38133.SCellVariants
