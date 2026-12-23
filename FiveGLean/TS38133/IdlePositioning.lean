/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.133 clauses 4.5, 4.5A and 4.6: positioning measurements in idle mode

Positioning measurements (DL RSTD, PRS-RSRP, PRS-RSRPP, DL RSCPD), also for RedCap UEs. The
measurement periods of these clauses are inputs; accuracy and report mapping requirements are
the clause numbers of clause 10 that they cite.
-/

namespace FiveGLean.TS38133.IdlePositioning

/-! ## Common rules -/

/-- The requirements apply to the DRX and eDRX configurations of idle mode. -/
@[req "REQ-38133-4.5.1-001" "REQ-38133-4.6.1-001"]
def appliesInConfiguration (drx edrx : Bool) : Bool := drx || edrx

/-- With several positioning requests each measurement period may be longer. -/
def periodBound (nRequests single extension : Nat) : Nat :=
  if 1 < nRequests then single + extension else single

@[req "REQ-38133-4.5.1-002" "REQ-38133-4.6.1-002"]
theorem periodBound_ge (n s e : Nat) : s ≤ periodBound n s e := by
  unfold periodBound; split <;> omega

/-- A request of the LMF via LPP triggers the requirements. -/
@[req "REQ-38133-4.5.2.1-001" "REQ-38133-4.5.3.1-001" "REQ-38133-4.5.4.1-001"
  "REQ-38133-4.5.5.1-001"]
def applies (requestReceived : Bool) : Bool := requestReceived

@[req "REQ-38133-4.6.2.1-001" "REQ-38133-4.6.3.1-001"]
def appliesRedCap (redCap requestReceived : Bool) : Bool := redCap && requestReceived

@[req "REQ-38133-4.6.4.1-001"]
def appliesRedCapRsrpp (requestReceived supportsRsrpp : Bool) : Bool :=
  requestReceived && supportsRsrpp

/-- The UE measures up to its capability within the measurement period, once both the assistance
data and the request are received. -/
def measurementOk (assistance request : Bool) (measured capability elapsed period : Nat) : Bool :=
  assistance && request && decide (measured ≤ capability) && decide (elapsed ≤ period)

@[req "REQ-38133-4.5.2.5-001" "REQ-38133-4.5.2.6-001" "REQ-38133-4.5.3.5-001"
  "REQ-38133-4.5.5.5-001"]
theorem measurementOk_needs (a r : Bool) (m c e p : Nat)
    (h : measurementOk a r m c e p = true) : a = true ∧ r = true ∧ e ≤ p := by
  simp [measurementOk, Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.2⟩

@[req "REQ-38133-4.6.2.5-001" "REQ-38133-4.6.3.5-001" "REQ-38133-4.5A.2-001"
  "REQ-38133-4.5A.3-001"]
theorem measurementOk_capability (a r : Bool) (m c e p : Nat)
    (h : measurementOk a r m c e p = true) : m ≤ c := by
  simp [measurementOk, Bool.and_eq_true] at h
  exact h.1.2

/-- One-shot and periodic time windows define their own measurement periods. -/
@[req "REQ-38133-4.5.5.5-002" "REQ-38133-4.5.5.5-003" "REQ-38133-4.5.5.5-004"]
def windowPeriod (oneShot periodic : Option Nat) (normal : Nat) : Nat :=
  oneShot.getD (periodic.getD normal)

/-! ## Continuity -/

/-- Events during an ongoing measurement. -/
inductive Event | cellReselection | toConnected
  deriving DecidableEq, Repr

/-- The measurement is completed after re-selection and continued in connected mode. -/
inductive Outcome | completeAfterSelection | continueInConnected
  deriving DecidableEq, Repr

def onEvent : Event → Outcome
  | .cellReselection => .completeAfterSelection
  | .toConnected => .continueInConnected

@[req "REQ-38133-4.5.2.5-002" "REQ-38133-4.5.2.6-002" "REQ-38133-4.5.3.5-003"
  "REQ-38133-4.5.5.5-005"]
theorem onEvent_reselection : onEvent .cellReselection = .completeAfterSelection := rfl

@[req "REQ-38133-4.5.2.5-003" "REQ-38133-4.5.2.6-003" "REQ-38133-4.5.3.5-004"
  "REQ-38133-4.5.5.5-006"]
theorem onEvent_connected : onEvent .toConnected = .continueInConnected := rfl

@[req "REQ-38133-4.6.2.5-002" "REQ-38133-4.6.3.5-003" "REQ-38133-4.5A.2-002"
  "REQ-38133-4.5A.3-002"]
def onReselection : Outcome := onEvent .cellReselection

@[req "REQ-38133-4.6.2.5-003" "REQ-38133-4.6.3.5-004" "REQ-38133-4.5A.2-003"]
def onTransitionToConnected : Outcome := onEvent .toConnected

/-! ## Report mapping and accuracy clauses -/

inductive Quantity | rstd | prsRsrp | prsRsrpp | rscpd
  deriving DecidableEq, Repr

/-- Report mapping clause of clause 10. -/
def mappingClause : Quantity → String
  | .rstd => "10.1.23.3"
  | .prsRsrp => "10.1.24.3"
  | .prsRsrpp => "10.1.38.3"
  | .rscpd => "10.1.43.3"

/-- Accuracy clause of clause 10. -/
def accuracyClause : Quantity → String
  | .rstd => "10.1.23.2"
  | .prsRsrp => "10.1.24.2"
  | .prsRsrpp => "10.1.38.2"
  | .rscpd => "10.1.43.2"

@[req "REQ-38133-4.5.2.4-001" "REQ-38133-4.5.3.4-001" "REQ-38133-4.5.4.4-001"
  "REQ-38133-4.5.5.4-001"]
theorem mappingClause_rstd : mappingClause .rstd = "10.1.23.3" := rfl

@[req "REQ-38133-4.5.5.4-002" "REQ-38133-4.6.3.4-001" "REQ-38133-4.6.4.4-001"]
theorem mappingClause_others :
    mappingClause .rscpd = "10.1.43.3" ∧ mappingClause .prsRsrp = "10.1.24.3" ∧
      mappingClause .prsRsrpp = "10.1.38.3" := ⟨rfl, rfl, rfl⟩

@[req "REQ-38133-4.5.2.4-002" "REQ-38133-4.5.2.5-004" "REQ-38133-4.5.5.4-003"
  "REQ-38133-4.5.5.5-007"]
theorem accuracyClause_rstd : accuracyClause .rstd = "10.1.23.2" := rfl

@[req "REQ-38133-4.5.3.4-002" "REQ-38133-4.5.3.5-005" "REQ-38133-4.5.4.4-002"]
theorem accuracyClause_rsrp :
    accuracyClause .prsRsrp = "10.1.24.2" ∧ accuracyClause .prsRsrpp = "10.1.38.2" := ⟨rfl, rfl⟩

@[req "REQ-38133-4.5.5.4-004" "REQ-38133-4.5.5.5-008"]
theorem accuracyClause_rscpd : accuracyClause .rscpd = "10.1.43.2" := rfl

/-- TDOA positioning: the DL RSTD accuracy clause of clause 4.5.2.6 is 10.1.23A.2. -/
@[req "REQ-38133-4.5.2.6-004"]
def rstdAggregatedAccuracyClause : String := "10.1.23A.2"

/-- DL AI/ML positioning: applies with the UE capability and the request. -/
@[req "REQ-38133-4.5A.1-001" "REQ-38133-4.5A.1-002"]
def aimlResponseOk (capability request : Bool) (elapsed limit : Nat) : Bool :=
  !(capability && request) || decide (elapsed ≤ limit)

/-! ## RedCap (clause 4.6) -/

/-- Reporting delay follows clause 4.5.2.4. -/
@[req "REQ-38133-4.6.2.4-001"]
def redCapReportingClause : String := "4.5.2.4"

/-- DL RSTD accuracy clause of a RedCap UE by receive antennas and frequency hopping. -/
def redCapRstdClause (rx : Nat) (fh : Bool) : String :=
  if fh then "10.1A.16.2.2" else if rx = 1 then "10.1A.16.2.1" else "10.1.23.2"

@[req "REQ-38133-4.6.2.4-002" "REQ-38133-4.6.2.4-003" "REQ-38133-4.6.2.4-004"
  "REQ-38133-4.6.2.4-005"]
theorem redCapRstdClause_table :
    redCapRstdClause 1 false = "10.1A.16.2.1" ∧ redCapRstdClause 2 false = "10.1.23.2" ∧
      redCapRstdClause 2 true = "10.1A.16.2.2" ∧ redCapRstdClause 1 true = "10.1A.16.2.2" := by
  decide

@[req "REQ-38133-4.6.2.5-004"]
def redCapRstdBaseAccuracy : String := "10.1.23.2"

/-- With RSTD configured together, PRS-RSRP meets the RSTD measurement requirements. -/
@[req "REQ-38133-4.5.3.5-002" "REQ-38133-4.6.3.5-002"]
def rsrpRequirementClause (withRstd redCap : Bool) : String :=
  if withRstd then (if redCap then "4.6.2" else "4.5.2") else (if redCap then "4.6.3" else "4.5.3")

/-- PRS-RSRP and PRS-RSRPP accuracy of RedCap: 1 Rx only in FR1, 2 Rx in FR1 and FR2. -/
@[req "REQ-38133-4.6.3.4-002" "REQ-38133-4.6.3.4-003" "REQ-38133-4.6.4.4-002"
  "REQ-38133-4.6.4.4-003"]
def redCapAccuracyDefined (rx : Nat) (fr2 : Bool) : Bool := rx = 2 || (rx = 1 && !fr2)

/-- Frequency hopping: the clause 4.5.2.5 applies with modifications, over the hopping
bandwidth. -/
@[req "REQ-38133-4.6.2.6-001" "REQ-38133-4.6.2.6-002" "REQ-38133-4.6.3.6-001"
  "REQ-38133-4.6.3.6-002"]
def hoppingBandwidthOk (measuredBw totalBw : Nat) : Bool := totalBw ≤ measuredBw

end FiveGLean.TS38133.IdlePositioning
