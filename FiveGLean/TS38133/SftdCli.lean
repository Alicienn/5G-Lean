/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38133.IntraFrequency

/-!
# TS 38.133 clauses 9.6 and 9.7: E-UTRA SFTD and cross link interference measurements
-/

namespace FiveGLean.TS38133.SftdCli

/-! ## SFTD between NR PCell and E-UTRA PSCell (clause 9.6) -/

@[req "REQ-38133-9.6.2.2-001"]
def noDrxMs (smtcMs : Nat) : Nat := max 200 (5 * smtcMs)

@[req "REQ-38133-9.6.2.2-002"]
def drxMs (drx smtcMs : Nat) : Nat := IntraFrequency.sftdDrxMs drx smtcMs

@[req "REQ-38133-9.6.2.2-003"]
def keepsRequirements (sameCarrier : Bool) : Bool := sameCarrier

@[req "REQ-38133-9.6.2.2-004"]
def afterChangesMs (changes t1Ms changeMs : Nat) : Nat :=
  IntraFrequency.sftdAfterChangesMs changes t1Ms changeMs

@[req "REQ-38133-9.6.2.2-005"]
def terminates (pcellChanged pscellCarrierChanged : Bool) : Bool :=
  pcellChanged || pscellCarrierChanged

@[req "REQ-38133-9.6.2.2-006"]
def accuracyClause : String := "10.1.21.1"

/-! ## Cross link interference (clause 9.7) -/

/-- SRS-RSRP and CLI-RSSI are measured within the active DL BWP, with a constant offset to
the downlink timing of at least `T_c * N_TA_offset`. -/
@[req "REQ-38133-9.7.1-001"]
def inActiveBwp (bwpStart bwpLength start length : Nat) : Bool :=
  decide (bwpStart ≤ start ∧ start + length ≤ bwpStart + bwpLength)

@[req "REQ-38133-9.7.1-002" "REQ-38133-9.7.1-003"]
def timingOffsetValid (offsetTc ntaOffsetTc : Nat) : Bool := decide (ntaOffsetTc ≤ offsetTc)

@[req "REQ-38133-9.7.2.1-001" "REQ-38133-9.7.3.1-001"]
def measuresConfigured (configured : Bool) : Bool := configured

@[req "REQ-38133-9.7.3.1-002"]
def rssiScs (activeBwpScsKHz : Nat) : Nat := activeBwpScsKHz

@[req "REQ-38133-9.7.2.2-001" "REQ-38133-9.7.2.2-002" "REQ-38133-9.7.2.2-003"]
def srsMeasurable (sideConditions rpAndEsIot : Bool) : Bool := sideConditions && rpAndEsIot

@[req "REQ-38133-9.7.3.2-001" "REQ-38133-9.7.3.2-002"]
def rssiMeasurable (sideConditions : Bool) : Bool := sideConditions

inductive ReportType where
  | cliPeriodical
  | cliEventTriggered
  | other
  deriving DecidableEq

@[req "REQ-38133-9.7.2.3-001" "REQ-38133-9.7.3.3-001"]
def reportAllowed (t : ReportType) : Bool := t != .other

/-- SRS-RSRP: -140 to -44 dBm; CLI-RSSI: -100 to -25 dBm, both 7 bits with 1 dB step. -/
@[req "REQ-38133-9.7.2.3-002"]
def srsRsrpDbm (dbm : Int) : Int := max (-140) (min dbm (-44))

@[req "REQ-38133-9.7.3.3-002"]
def cliRssiDbm (dbm : Int) : Int := max (-100) (min dbm (-25))

theorem cliRssi_range (d : Int) : -100 ≤ cliRssiDbm d ∧ cliRssiDbm d ≤ -25 := by
  unfold cliRssiDbm
  omega

@[req "REQ-38133-9.7.2.3.1-001" "REQ-38133-9.7.2.3.2-001" "REQ-38133-9.7.2.3.3-001"]
def srsReportClause : String := "10.1.22.1"

@[req "REQ-38133-9.7.3.3.1-001" "REQ-38133-9.7.3.3.2-001" "REQ-38133-9.7.3.3.3-001"]
def rssiReportClause : String := "10.1.22.2"

@[req "REQ-38133-9.7.2.3.2-002" "REQ-38133-9.7.3.3.2-002"]
def firstReportClause (rssi : Bool) : String := if rssi then "9.7.3.3.3" else "9.7.2.3.3"

@[req "REQ-38133-9.7.2.3.3-002" "REQ-38133-9.7.3.3.3-002"]
def sendsEventReport (criterionFulfilled : Bool) : Bool := criterionFulfilled

/-- At most 8 SRS to monitor. -/
@[req "REQ-38133-9.7.2.4-001"]
def srsCapabilityOk (srsResources : Nat) : Bool := decide (srsResources ≤ 8)

/-- At most 64 CLI-RSSI resources. -/
@[req "REQ-38133-9.7.3.4-001"]
def rssiCapabilityOk (resources : Nat) : Bool := decide (resources ≤ 64)

@[req "REQ-38133-9.7.2.5-001" "REQ-38133-9.7.3.5-001"]
def reportedWithin (elapsedMs periodMs : Nat) : Bool := decide (elapsedMs ≤ periodMs)

/-- One sample per configured resource occurrence. -/
@[req "REQ-38133-9.7.3.5-002"]
def rssiSamples (occurrences : Nat) : Nat := occurrences

end FiveGLean.TS38133.SftdCli
