/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.133 clause 7.8: interruptions with E-UTRA carrier aggregation

Longest interruption, in subframes, on the PCell and on activated SCells when SCells are added,
released, activated, deactivated, hibernated or measured, and when SRS carrier based switching
is performed. `sameBand` tells whether the interrupted cell is in the same band as one of the
SCells concerned.
-/

namespace FiveGLean.TS36133

open FiveGLean.Spec

/-! ## Reconfiguration and MAC commands -/

/-- Addition, release, activation or deactivation of SCells by one message or MAC control
element (7.8.2.1 to 7.8.2.4, 7.8.2.7, 7.8.2.8): 5 subframes in the same band, 1 otherwise. -/
def scellChangeInterruption (sameBand : Bool) : Nat := if sameBand then 5 else 1

/-- Direct activation or hibernation by RRC (7.8.2.21): 5 subframes in the same band, 2
otherwise. It lies within the direct activation delay. -/
@[req "REQ-36133-7.8.2.21-002"]
def directActivationInterruption (sameBand : Bool) : Nat := if sameBand then 5 else 2

/-- A dormant SCell activated, deactivated or hibernated (7.8.2.14 to 7.8.2.16, 7.8.2.20): 1
subframe outside the band, 2 in the band of an FDD SCell without MBSFN subframes on the
interrupted cell, 5 otherwise. -/
def dormantChangeInterruption (sameBand fddScell mbsfn : Bool) : Nat :=
  if !sameBand then 1 else if fddScell && !mbsfn then 2 else 5

/-- Interruptions of CQI reports and measurements of dormant SCells have the same limits. -/
@[req "REQ-36133-7.8.2.17-001" "REQ-36133-7.8.2.18-001"]
def dormantMeasureInterruption (sameBand fddScell mbsfn : Bool) : Nat :=
  dormantChangeInterruption sameBand fddScell mbsfn

theorem dormantChange_le_change (sameBand fdd mbsfn : Bool) :
    dormantChangeInterruption sameBand fdd mbsfn ≤ scellChangeInterruption sameBand := by
  cases sameBand <;> cases fdd <;> cases mbsfn <;> decide

/-- Sequential procedures, one started before the previous completed, may interrupt at most for
the sum of their allowed interruptions. -/
@[req "REQ-36133-7.8.2.10-001"]
def sequentialInterruptionOk (allowed : List Nat) (observed : Nat) : Bool :=
  decide (observed ≤ allowed.sum)

/-- One procedure alone is bounded by its own limit. -/
theorem sequentialInterruptionOk_single (a o : Nat) :
    sequentialInterruptionOk [a] o = decide (o ≤ a) := by
  unfold sequentialInterruptionOk
  congr 2

/-! ## Measurements on deactivated SCells -/

/-- Measurement gap configuration relevant to autonomous interruptions. -/
structure GapContext where
  /-- The UE supports `ncsg-r14` and uses NCSG pattern 0 to 3. -/
  ncsg : Bool
  /-- Gap pattern 0 or 1 is configured. -/
  gp01 : Bool
  /-- There is an inter-frequency or inter-RAT layer to monitor in those gaps. -/
  interLayers : Bool

/-- With NCSG, or with gap pattern 0 or 1 and nothing else to monitor, the UE may not interrupt
outside the gaps. -/
@[req "REQ-36133-7.8.2.6-001" "REQ-36133-7.8.2.6-002" "REQ-36133-7.8.2.12-001"
  "REQ-36133-7.8.2.12-002"]
def autonomousForbidden (g : GapContext) : Bool := g.ncsg || (g.gp01 && !g.interLayers)

/-- Whether an interruption for a measurement of a deactivated SCell is allowed: the
`measCycleSCell` is at least 640 ms, or the network set `allowInterruptions`. The missed
ACK/NACK probability is then at most 0.5 %. -/
def deactivatedMeasureAllowed (g : GapContext) (measCycleMs : Nat) (allowInterruptions : Bool) :
    Bool :=
  !autonomousForbidden g && (allowInterruptions || decide (640 ≤ measCycleMs))

/-- Limit of each such interruption (7.8.2.5, 7.8.2.6): 5 subframes for an intra-band
measurement, 1 for an inter-band one. -/
@[req "REQ-36133-7.8.2.5-002" "REQ-36133-7.8.2.6-003"]
def deactivatedMeasureInterruption (intraBand : Bool) : Nat := if intraBand then 5 else 1

/-- Limit on the PCell and on activated SCells with several deactivated SCells (7.8.2.9). -/
@[req "REQ-36133-7.8.2.9-003" "REQ-36133-7.8.2.9-004" "REQ-36133-7.8.2.9-005"
  "REQ-36133-7.8.2.9-012"]
def measureInterruptionLimit (sameBand : Bool) : Nat := if sameBand then 5 else 1

/-- When the PCell shares no band with the deactivated SCells and the gaps cover the
measurement, no autonomous interruption is allowed (7.8.2.9). -/
@[req "REQ-36133-7.8.2.9-001" "REQ-36133-7.8.2.9-002"]
def interBandForbidden (sameBand : Bool) (g : GapContext) : Bool :=
  !sameBand && autonomousForbidden g

/-- The RSSI measurements of an SCell without PCell band (7.8.2.11, 7.8.2.12): allowed when the
`rmtc-Period` or `measCycleSCell` is 640 ms or longer, or, with several deactivated SCells,
when the RSSI windows are not all within 20 ms. -/
def rssiInterruptionAllowed (several windowsWithin20 : Bool) (rmtcMs measCycleMs : Nat) : Bool :=
  decide (640 ≤ rmtcMs) || decide (640 ≤ measCycleMs) || (several && !windowsWithin20)

/-- Limit of an RSSI interruption: 1 subframe on the PCell, 5 on an activated SCell. -/
@[req "REQ-36133-7.8.2.11-001" "REQ-36133-7.8.2.12-003" "REQ-36133-7.8.2.12-004"
  "REQ-36133-7.8.2.12-005"]
def rssiInterruption (onPcell : Bool) : Nat := if onPcell then 1 else 5

/-- With one deactivated SCell and both periods below 640 ms there is no interruption. -/
theorem rssiInterruption_short (r m : Nat) (hr : r < 640) (hm : m < 640) (w : Bool) :
    rssiInterruptionAllowed false w r m = false := by
  simp [rssiInterruptionAllowed]; omega

/-! ## SRS carrier based switching -/

/-- Conditions for SRS carrier based switching to a PUSCH-less SCell. -/
structure SrsSwitch where
  /-- The source is a configured CC and the target another activated TDD CC. -/
  validCarriers : Bool
  /-- The target is indicated by DCI or PDCCH, or configured by RRC. -/
  indicated : Bool
  /-- `srs-SwitchFromServCellIndex` names the interrupted serving cell. -/
  fromIndexGiven : Bool
  /-- No collision with higher priority transmissions, or with PDCCH in subframes 0 and 5. -/
  noCollision : Bool
  /-- The UE can receive and transmit at once, or the transmission avoids DL subframes 0, 5. -/
  duplexOk : Bool

/-- The UE switches only if every condition holds. -/
@[req "REQ-36133-7.8.2.13-001" "REQ-36133-7.8.2.13-002"]
def srsSwitchAllowed (s : SrsSwitch) : Bool :=
  s.validCarriers && s.indicated && s.fromIndexGiven && s.noCollision && s.duplexOk

/-- Interruption on each CC when switching to or from the PUSCH-less SCC: 2 subframes. -/
@[req "REQ-36133-7.8.2.13-003" "REQ-36133-7.8.2.13-004"]
def srsSwitchInterruption : Nat := 2

end FiveGLean.TS36133
