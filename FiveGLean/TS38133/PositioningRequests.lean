/-
Copyright (c) 2026 FiveGLean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# Positioning requests that trigger the measurement requirements (TS 38.133 clauses 4 to 12)

Positioning measurement requirements apply once the matching request has been received, the
measurement period starts when both the assistance data and the request are in, and for periodic
location reporting one measurement is made per reporting period.
-/

namespace FiveGLean.TS38133.PositioningRequests

/-- The measurement the location server asks for. -/
inductive Requested where
  | rstd
  | rsrp
  | rsrpp
  | rscpd
  | rscp
  | ueRxTx
  | ecid
  | aiml
  | slRstd
  | slRsrp
  | slRxTx
  | slRtoa
  | slAnyRequest
  deriving DecidableEq, Repr

/-- The requirements of a clause that needs `needed` apply when that request was received. -/
def requirementsApply (needed : Requested) (received : List Requested) : Bool :=
  received.contains needed

/-- With no request received, no positioning requirement applies. -/
theorem nothing_applies_without_request (needed : Requested) :
    requirementsApply needed [] = false := rfl

/-- The measurement period starts when the last of the assistance data and the request has been
received. -/
def periodStart (assistanceAt requestAt : Nat) : Nat :=
  max assistanceAt requestAt

/-- The period never starts before either message. -/
theorem periodStart_ge (a r : Nat) : a ≤ periodStart a r ∧ r ≤ periodStart a r :=
  ⟨Nat.le_max_left a r, Nat.le_max_right a r⟩

/-- Time at which the report for periodic reporting period `k` is activated. -/
def reportTime (start interval k : Nat) : Nat :=
  start + (k + 1) * interval

/-- Consecutive reports are one reporting period apart. -/
theorem reportTime_step (start interval k : Nat) :
    reportTime start interval (k + 1) = reportTime start interval k + interval := by
  simp only [reportTime, Nat.succ_mul]; omega

/-- A measurement made at the start of period `k` is finished by its report time when the
measurement period fits in the reporting period. -/
def measurementFits (start interval period k : Nat) : Bool :=
  decide (start + k * interval + period ≤ reportTime start interval k)

/-- The measurement fits exactly when the period is not longer than the reporting period. -/
theorem measurementFits_iff (start interval period k : Nat) :
    measurementFits start interval period k = true ↔ period ≤ interval := by
  simp only [measurementFits, reportTime, decide_eq_true_eq, Nat.succ_mul]; omega

/-- Clauses requiring a `slAnyRequest` request apply only after it was received. -/
@[req "REQ-38133-10.4A.5.2.1-001" "REQ-38133-12.12-031"]
theorem slAnyRequest_clauses (received : List Requested) :
    requirementsApply .slAnyRequest received = true ↔ .slAnyRequest ∈ received := by
  simp [requirementsApply]

/-- Clauses requiring a `slRstd` request apply only after it was received. -/
@[req "REQ-38133-12.12-009"]
theorem slRstd_clauses (received : List Requested) :
    requirementsApply .slRstd received = true ↔ .slRstd ∈ received := by
  simp [requirementsApply]

/-- Clauses requiring a `slRsrp` request apply only after it was received. -/
@[req "REQ-38133-12.12-017"]
theorem slRsrp_clauses (received : List Requested) :
    requirementsApply .slRsrp received = true ↔ .slRsrp ∈ received := by
  simp [requirementsApply]

/-- Clauses requiring a `slRxTx` request apply only after it was received. -/
@[req "REQ-38133-12.12-024"]
theorem slRxTx_clauses (received : List Requested) :
    requirementsApply .slRxTx received = true ↔ .slRxTx ∈ received := by
  simp [requirementsApply]

/-- Clauses requiring a `slRtoa` request apply only after it was received. -/
@[req "REQ-38133-12.12-049"]
theorem slRtoa_clauses (received : List Requested) :
    requirementsApply .slRtoa received = true ↔ .slRtoa ∈ received := by
  simp [requirementsApply]

/-- Clauses requiring a `rstd` request apply only after it was received. -/
@[req "REQ-38133-4.5.2.1-001" "REQ-38133-5.6.2.1-001" "REQ-38133-9.9.2.1-001"]
theorem rstd_clauses (received : List Requested) :
    requirementsApply .rstd received = true ↔ .rstd ∈ received := by
  simp [requirementsApply]

/-- Clauses requiring a `rsrp` request apply only after it was received. -/
@[req "REQ-38133-4.5.3.1-001" "REQ-38133-9.9.3.1-001"]
theorem rsrp_clauses (received : List Requested) :
    requirementsApply .rsrp received = true ↔ .rsrp ∈ received := by
  simp [requirementsApply]

/-- Clauses requiring a `rsrpp` request apply only after it was received. -/
@[req "REQ-38133-4.5.4.1-001" "REQ-38133-5.6.5.1-001"]
theorem rsrpp_clauses (received : List Requested) :
    requirementsApply .rsrpp received = true ↔ .rsrpp ∈ received := by
  simp [requirementsApply]

/-- Clauses requiring a `rscpd` request apply only after it was received. -/
@[req "REQ-38133-4.5.5.1-001" "REQ-38133-5.6.7.1-001" "REQ-38133-9.9.7.1-001"]
theorem rscpd_clauses (received : List Requested) :
    requirementsApply .rscpd received = true ↔ .rscpd ∈ received := by
  simp [requirementsApply]

/-- Clauses requiring a `ueRxTx` request apply only after it was received. -/
@[req "REQ-38133-5.6.4.1-001" "REQ-38133-9.9.4.1-001" "REQ-38133-9.9C.4.1-001"]
theorem ueRxTx_clauses (received : List Requested) :
    requirementsApply .ueRxTx received = true ↔ .ueRxTx ∈ received := by
  simp [requirementsApply]

/-- Clauses requiring a `rscp` request apply only after it was received. -/
@[req "REQ-38133-5.6.8.1-001" "REQ-38133-9.9.8.1-001"]
theorem rscp_clauses (received : List Requested) :
    requirementsApply .rscp received = true ↔ .rscp ∈ received := by
  simp [requirementsApply]

/-- Clauses requiring a `ecid` request apply only after it was received. -/
@[req "REQ-38133-9.4.5.1.1-001" "REQ-38133-9.4.5.2.1-001" "REQ-38133-9.9.5.1-001"]
theorem ecid_clauses (received : List Requested) :
    requirementsApply .ecid received = true ↔ .ecid ∈ received := by
  simp [requirementsApply]

/-- For a `rstd` request the period runs from the later of the two messages. -/
@[req "REQ-38133-9.9.2.10-001" "REQ-38133-9.9.2.5-001"
  "REQ-38133-9.9.2.7-001" "REQ-38133-9.9A.2.5.1-001"]
theorem rstd_start_0 (assistanceAt requestAt : Nat) :
    assistanceAt ≤ periodStart assistanceAt requestAt ∧
      requestAt ≤ periodStart assistanceAt requestAt :=
  periodStart_ge assistanceAt requestAt

/-- For a `rstd` request the period runs from the later of the two messages. -/
@[req "REQ-38133-9.9A.2.5.2-001" "REQ-38133-9.9A.2.6.1-001"]
theorem rstd_start_1 (assistanceAt requestAt : Nat) :
    assistanceAt ≤ periodStart assistanceAt requestAt ∧
      requestAt ≤ periodStart assistanceAt requestAt :=
  periodStart_ge assistanceAt requestAt

/-- For a `rsrp` request the period runs from the later of the two messages. -/
@[req "REQ-38133-9.9.3.5-001" "REQ-38133-9.9.3.6-001"
  "REQ-38133-9.9A.3.5.1-001" "REQ-38133-9.9A.3.5.2-001"]
theorem rsrp_start_0 (assistanceAt requestAt : Nat) :
    assistanceAt ≤ periodStart assistanceAt requestAt ∧
      requestAt ≤ periodStart assistanceAt requestAt :=
  periodStart_ge assistanceAt requestAt

/-- For a `rsrp` request the period runs from the later of the two messages. -/
@[req "REQ-38133-9.9A.3.6.1-001"]
theorem rsrp_start_1 (assistanceAt requestAt : Nat) :
    assistanceAt ≤ periodStart assistanceAt requestAt ∧
      requestAt ≤ periodStart assistanceAt requestAt :=
  periodStart_ge assistanceAt requestAt

/-- For a `ueRxTx` request the period runs from the later of the two messages. -/
@[req "REQ-38133-9.9.4.5-001" "REQ-38133-9.9.4.6-001"
  "REQ-38133-9.9.4.9-001" "REQ-38133-9.9C.4.5-001"]
theorem ueRxTx_start_0 (assistanceAt requestAt : Nat) :
    assistanceAt ≤ periodStart assistanceAt requestAt ∧
      requestAt ≤ periodStart assistanceAt requestAt :=
  periodStart_ge assistanceAt requestAt

/-- For a `ueRxTx` request the period runs from the later of the two messages. -/
@[req "REQ-38133-9.9C.4.6-001"]
theorem ueRxTx_start_1 (assistanceAt requestAt : Nat) :
    assistanceAt ≤ periodStart assistanceAt requestAt ∧
      requestAt ≤ periodStart assistanceAt requestAt :=
  periodStart_ge assistanceAt requestAt

/-- For a `aiml` request the period runs from the later of the two messages. -/
@[req "REQ-38133-9.9E.5-001" "REQ-38133-9.9E.6-001" "REQ-38133-9.9E.7-001"]
theorem aiml_start (assistanceAt requestAt : Nat) :
    assistanceAt ≤ periodStart assistanceAt requestAt ∧
      requestAt ≤ periodStart assistanceAt requestAt :=
  periodStart_ge assistanceAt requestAt

/-- Deferred MT-LR "Periodic Location": a measurement in each reporting period, reported when
the periodic timer expires. -/
@[req "REQ-38133-9.9.2.10-004" "REQ-38133-9.9.2.5-002"
  "REQ-38133-9.9.3.5-002" "REQ-38133-9.9.4.5-002"]
theorem periodic_location_0 (start interval period k : Nat) (h : period ≤ interval) :
    measurementFits start interval period k = true :=
  (measurementFits_iff start interval period k).mpr h

/-- Deferred MT-LR "Periodic Location": a measurement in each reporting period, reported when
the periodic timer expires. -/
@[req "REQ-38133-9.9.4.9-004" "REQ-38133-9.9.7.5-005"
  "REQ-38133-9.9.8.5-005" "REQ-38133-9.9A.2.5.1-002"]
theorem periodic_location_1 (start interval period k : Nat) (h : period ≤ interval) :
    measurementFits start interval period k = true :=
  (measurementFits_iff start interval period k).mpr h

/-- Deferred MT-LR "Periodic Location": a measurement in each reporting period, reported when
the periodic timer expires. -/
@[req "REQ-38133-9.9A.3.5.1-002" "REQ-38133-9.9C.4.5-002"
  "REQ-38133-9.9E.5-002" "REQ-38133-9.9E.7-002"]
theorem periodic_location_2 (start interval period k : Nat) (h : period ≤ interval) :
    measurementFits start interval period k = true :=
  (measurementFits_iff start interval period k).mpr h

end FiveGLean.TS38133.PositioningRequests
