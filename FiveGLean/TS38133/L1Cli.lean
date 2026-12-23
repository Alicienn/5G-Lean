/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.133 clause 9.18: layer 1 cross link interference measurements

L1-SRS-RSRP and L1-CLI-RSSI measurability, capability and reporting.
-/

namespace FiveGLean.TS38133.L1Cli

@[req "REQ-38133-9.18.1-001"]
def measures (capable inActiveDlBwp : Bool) : Bool := capable && inActiveDlBwp

@[req "REQ-38133-9.18.1-002"]
def servingCellKinds : List String := ["PCell", "PSCell", "SCell"]

/-! ## L1-SRS-RSRP (9.18.2) -/

@[req "REQ-38133-9.18.2.1-001"]
def measuresSrs (configuredByNetwork : Bool) : Bool := configuredByNetwork

/-- The implementation chooses the constant offset to the downlink timing, at least
`T_cNTA_offset`. -/

@[req "REQ-38133-9.18.2.1-002" "REQ-38133-9.18.2.1-003"]
def timingOffsetOk (offsetTc minimumTc : Nat) : Bool := decide (minimumTc ≤ offsetTc)

@[req "REQ-38133-9.18.2.2-001" "REQ-38133-9.18.2.2-002"
  "REQ-38133-9.18.2.2-003"]
def srsMeasurable (sideConditions rpAndEsIot : Bool) : Bool := sideConditions && rpAndEsIot

@[req "REQ-38133-9.18.2.3-001"]
def sendsSrsReport (cliSrsRsrpConfigured aperiodicConfigured : Bool) : Bool :=
  cliSrsRsrpConfigured && aperiodicConfigured

@[req "REQ-38133-9.18.2.3-002"]
def srsReportedDbm (dbm : Int) : Int := max (-140) (min dbm (-44))

@[req "REQ-38133-9.18.2.3-003"]
def usesDifferentialReporting (nrofReported : Nat) : Bool := decide (1 < nrofReported)

@[req "REQ-38133-9.18.2.3.1-001"]
def reportAccuracyClause : String := "10"

@[req "REQ-38133-9.18.2.3.1-002" "REQ-38133-9.18.3.3.2-002"]
def sendsAperiodic (dciTrigger : Bool) : Bool := dciTrigger

@[req "REQ-38133-9.18.2.3.1-003" "REQ-38133-9.18.3.3.2-003"]
def aperiodicTimingClause : String := "38.214 6.1.2.1"

@[req "REQ-38133-9.18.2.4-001"]
def srsWithinCapability (configured capability : Nat) : Bool := decide (configured ≤ capability)

@[req "REQ-38133-9.18.2.5-001" "REQ-38133-9.18.2.5-002"]
def reportsSrsPeriodic (periodicOrSemiPersistent : Bool) : Bool := periodicOrSemiPersistent

/-! ## L1-CLI-RSSI (9.18.3) -/

@[req "REQ-38133-9.18.3.1-001"]
def measuresRssi (configuredByNetwork : Bool) : Bool := configuredByNetwork

@[req "REQ-38133-9.18.3.1-002" "REQ-38133-9.18.3.1-003"]
def subbandsMeasured (spansTwoDlSubbands inUlSubband : Bool) : Nat :=
  if !inUlSubband && spansTwoDlSubbands then 2 else 1

@[req "REQ-38133-9.18.3.1-004"]
def rssiTimingOffsetTc : Nat := 0

@[req "REQ-38133-9.18.3.2-001" "REQ-38133-9.18.3.2-002"]
def rssiMeasurable (sideConditions : Bool) : Bool := sideConditions

@[req "REQ-38133-9.18.3.3-001"]
def sendsRssiReport (cliRssiConfigured periodicOrAperiodic : Bool) : Bool :=
  cliRssiConfigured && periodicOrAperiodic

@[req "REQ-38133-9.18.3.3-002"]
def rssiReportedDbm (dbm : Int) : Int := max (-100) (min dbm (-25))

@[req "REQ-38133-9.18.3.3-003"]
def rssiDifferentialReporting (nrofReported : Nat) : Bool := usesDifferentialReporting nrofReported

@[req "REQ-38133-9.18.3.3.1-001" "REQ-38133-9.18.3.3.2-001"]
def rssiAccuracyClause : String := "10"

@[req "REQ-38133-9.18.3.3.1-002"]
def periodicityClause : String := "38.214 5.2.1.4"

@[req "REQ-38133-9.18.3.4-001"]
def rssiWithinCapability (configured capability : Nat) : Bool := decide (configured ≤ capability)

@[req "REQ-38133-9.18.3.5-001" "REQ-38133-9.18.3.5-002"]
def reportsRssiPeriodic (supportsRssi configured : Bool) : Bool := supportsRssi && configured

end FiveGLean.TS38133.L1Cli
