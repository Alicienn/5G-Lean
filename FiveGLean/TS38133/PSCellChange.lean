/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38133.TciSwitching

/-!
# TS 38.133 clauses 8.8, 8.9, 8.11 and 8.17: PSCell addition, release, change and SCG
activation

All durations are in ms, subframe and slot numbers count from the command. Component times
that depend on the radio conditions are inputs.
-/

namespace FiveGLean.TS38133.PSCellChange

open TciSwitching

/-! ## E-UTRAN PSCell in NE-DC (clause 8.8) -/

@[req "REQ-38133-8.8.1-001"]
def eutraPscellApplies (neDc : Bool) : Bool := neDc

@[req "REQ-38133-8.8.2-001"]
def pcellConfigured (pcell : Bool) (_scells : Nat) : Bool := pcell

/-- `T_config = T_RRC + T_activation + 50 + T_DU`; activation takes 20 ms for a known cell and
30 ms for an unknown one found at the first attempt. -/
def eutraConfigMs (tRrc : Nat) (known : Bool) (tDu : Nat) : Nat :=
  tRrc + (if known then 20 else 30) + 50 + tDu

@[req "REQ-38133-8.8.2-002"]
def eutraAddDeadline (n tRrc : Nat) (known : Bool) (tDu : Nat) : Nat :=
  n + eutraConfigMs tRrc known tDu

@[req "REQ-38133-8.8.3-001"]
def eutraReleaseDeadline (n tRrc : Nat) : Nat := n + tRrc

/-! ## NR PSCell addition and release (clauses 8.9, 8.9B) -/

@[req "REQ-38133-8.9.1-001" "REQ-38133-8.9B.1-001"]
def additionApplies (nrDc : Bool) : Bool := nrDc

@[req "REQ-38133-8.9.2-001" "REQ-38133-8.9B.2-001" "REQ-38133-8.9A.2-001"
  "REQ-38133-8.9C.2-001"]
def onlyPcellFr1 (scells : Nat) (pcellFr1 : Bool) : Bool := scells == 0 && pcellFr1

/-- `T_config_PSCell = T_RRC + T_processing + T_search + T_delta + T_DU + 2`, with
`T_processing` 20 ms for an FR1 and 40 ms for an FR2 target. -/
def pscellConfigMs (tRrc : Nat) (targetFr2 : Bool) (tSearch tDelta tDu : Nat) : Nat :=
  tRrc + (if targetFr2 then 40 else 20) + tSearch + tDelta + tDu + 2

@[req "REQ-38133-8.9.2-002" "REQ-38133-8.9B.2-002"]
def pscellAddDeadline (n mu tRrc : Nat) (targetFr2 : Bool) (tSearch tDelta tDu : Nat) : Nat :=
  n + slots mu (pscellConfigMs tRrc targetFr2 tSearch tDelta tDu)

@[req "REQ-38133-8.9.3-001" "REQ-38133-8.9B.3-001"]
def releaseApplies (pcell : Bool) (pscells : Nat) : Bool := pcell && pscells == 1

@[req "REQ-38133-8.9.3-002" "REQ-38133-8.9B.3-002"]
def pscellReleaseDeadline (n mu tRrc : Nat) : Nat := n + slots mu tRrc

/-! ## Conditional PSCell addition (clauses 8.9A, 8.9C) -/

/-- `T_RRC + T_Event_DU + T_measure + T_UE_preparation + T_processing + T_delta + T_DU + 2`;
subsequent conditional changes have no `T_RRC`. -/
def conditionalConfigMs (tRrc event measure prep processing delta du : Nat) : Nat :=
  tRrc + event + measure + prep + processing + delta + du + 2

@[req "REQ-38133-8.9A.1-001" "REQ-38133-8.9C.1-001"]
def conditionalAdditionApplies (nrDcOrEnDc : Bool) : Bool := nrDcOrEnDc

@[req "REQ-38133-8.9A.2-002"]
def conditionalAddDeadline (n tRrc event measure prep processing delta du : Nat) : Nat :=
  n + conditionalConfigMs tRrc event measure prep processing delta du

/-- After confirming the release of the old cell group, without an RRC processing term. -/
@[req "REQ-38133-8.9C.2-002"]
def subsequentAddDeadline (n event measure prep processing delta du : Nat) : Nat :=
  n + conditionalConfigMs 0 event measure prep processing delta du

/-- The measurement without TTT and L3 filtering is within the identification time. -/
@[req "REQ-38133-8.9A.2.1-001" "REQ-38133-8.9C.2.1-001"]
def additionMeasurementOk (measureMs identifyMs : Nat) : Bool := decide (measureMs < identifyMs)

/-- A cell detectable for the identification time that reappears within a short gap keeps
being measured. -/
@[req "REQ-38133-8.9A.2.1-002" "REQ-38133-8.9C.2.1-002"]
def reappearedKnown (detectedMs identifyMs : Nat) (reappeared : Bool) : Bool :=
  decide (identifyMs ≤ detectedMs) && reappeared

/-! ## PSCell change (clauses 8.11, 8.11A, 8.11B, 8.11D, 8.11E) -/

@[req "REQ-38133-8.11-001" "REQ-38133-8.11A-001" "REQ-38133-8.11B.1-001"
  "REQ-38133-8.11D.1-001"]
def changeApplies (nrDcOrEnDc : Bool) : Bool := nrDcOrEnDc

@[req "REQ-38133-8.11E.1-001"]
def subsequentChangeApplies (nrDc : Bool) : Bool := nrDc

/-- The PRACH deadline is that of PSCell addition (NR-DC) or of TS 36.133 (EN-DC). -/
@[req "REQ-38133-8.11-002" "REQ-38133-8.11A-002"]
def changeClause (nrDc : Bool) : String := if nrDc then "8.9.2" else "TS 36.133 7.31.2"

/-- Slot `n` is the last slot overlapping with the PDSCH carrying the change. -/
@[req "REQ-38133-8.11-003" "REQ-38133-8.11A-003"]
def lastPdschSlot (firstSlot lengthSlots : Nat) : Nat := firstSlot + lengthSlots - 1

/-- `T_processing`: 20 ms within a frequency range, 40 ms across. -/
@[req "REQ-38133-8.11-004" "REQ-38133-8.11-005" "REQ-38133-8.11A-004"
  "REQ-38133-8.11A-005"]
def changeProcessingMs (sameFr : Bool) : Nat := if sameFr then 20 else 40

/-- The RRC delay of TS 36.331 for a command embedded in E-UTRA RRC, else of TS 38.331. -/
@[req "REQ-38133-8.11-006" "REQ-38133-8.11A-006"]
def changeRrcDelay (inEutraRrc : Bool) (eutra nr : Nat) : Nat := if inEutraRrc then eutra else nr

/-- A RedCap-like UE on a 12 PRB SSB cell sends PRACH in FR1 accordingly. -/
@[req "REQ-38133-8.11-007"]
def smallSsbPrachApplies (supports3Mhz : Bool) (ssbPrb : Nat) : Bool :=
  supports3Mhz && ssbPrb == 12

@[req "REQ-38133-8.11B.2-001" "REQ-38133-8.11D.2-001" "REQ-38133-8.11E.2-001"]
def conditionalOnlyPcell (scells : Nat) (pcellFr1 : Bool) : Bool := onlyPcellFr1 scells pcellFr1

@[req "REQ-38133-8.11B.2-002" "REQ-38133-8.11D.2-002"]
def conditionalChangeDeadline (n tRrc event measure prep processing delta du : Nat) : Nat :=
  n + conditionalConfigMs tRrc event measure prep processing delta du

@[req "REQ-38133-8.11E.2-002"]
def subsequentChangeDeadline (n event measure prep processing delta du : Nat) : Nat :=
  n + conditionalConfigMs 0 event measure prep processing delta du

@[req "REQ-38133-8.11B.2.1-001" "REQ-38133-8.11B.2.1-002" "REQ-38133-8.11D.2.1-001"
  "REQ-38133-8.11D.2.1-002"]
def changeMeasurementOk (measureMs identifyMs : Nat) : Bool := additionMeasurementOk measureMs identifyMs

@[req "REQ-38133-8.11E.2.1-001" "REQ-38133-8.11E.2.1-002"]
def subsequentMeasurementOk (measureMs identifyMs : Nat) : Bool :=
  additionMeasurementOk measureMs identifyMs

@[req "REQ-38133-8.11B.2.1-003" "REQ-38133-8.11D.2.1-003" "REQ-38133-8.11E.2.1-003"]
def changeReappearedKnown (detectedMs identifyMs : Nat) (reappeared : Bool) : Bool :=
  reappearedKnown detectedMs identifyMs reappeared

/-! ## SCG activation and deactivation (clause 8.17) -/

@[req "REQ-38133-8.17.1-001" "REQ-38133-8.17.1-002"]
def scgActivationApplies (nrDc : Bool) : Bool := nrDc

@[req "REQ-38133-8.17.2-001"]
def oneDeactivatedScg (scgs : Nat) : Bool := scgs == 1

@[req "REQ-38133-8.17.2-002"]
def scgDelayDependsOnConditions (rachBased known parameterModified : Bool) :
    Bool × Bool × Bool :=
  (rachBased, known, parameterModified)

/-- `T_processing` is 20 ms if a PSCell parameter changes, else 5 ms. -/
def scgActivationMs (tRrc : Nat) (modified : Bool) (tSearch tDelta tIu : Nat) : Nat :=
  tRrc + (if modified then 20 else 5) + tSearch + tDelta + tIu + 2

@[req "REQ-38133-8.17.2-003"]
def scgActivationDeadline (n mu tRrc : Nat) (modified : Bool) (tSearch tDelta tIu : Nat) : Nat :=
  n + slots mu (scgActivationMs tRrc modified tSearch tDelta tIu)

@[req "REQ-38133-8.17.3-001"]
def scgDeactivationApplies (pcell pscell : Bool) : Bool := pcell && pscell

@[req "REQ-38133-8.17.3-002" "REQ-38133-8.17.3-003"]
def scgDeactivationDeadline (n mu tRrc : Nat) : Nat := n + slots mu tRrc

example : eutraConfigMs 20 true 30 = 120 := by decide
example : pscellConfigMs 16 false 0 20 20 = 78 := by decide

end FiveGLean.TS38133.PSCellChange
