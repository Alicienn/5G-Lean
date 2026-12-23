/-
Copyright (c) 2026 FiveGLean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# When the UE may send a measurement report (TS 38.133 clauses 9 and 9.x)

Reports of configured report kinds are only sent for an active BWP and, for semi-persistent and
aperiodic reports, only after the triggering command; event-triggered reports need a fulfilled
reporting criterion.
-/

namespace FiveGLean.TS38133.ReportingRules

/-- The measurement quantity being reported, by the clause that defines it. -/
inductive Quantity where
  | l1RsrpOtherPci
  | l1RsrpNeighbour
  | l1RsrpOdSsb
  | cjtc
  | l1Cli
  | l1Rsrp
  | l1RsrpScell
  | l1RsrpRedCap
  | l1RsrpCca
  | l1RsrpNtn
  | l1RsrpAtg
  | pCriL1Rsrp
  | l1Sinr
  | l1SinrNtn
  deriving DecidableEq, Repr

/-- The kind of report configuration. -/
inductive ReportKind where
  | periodic
  | semiPersistentPusch
  | semiPersistentPucch
  | aperiodic
  deriving DecidableEq, Repr

/-- What the UE has seen when a report is due. -/
structure Context where
  /-- the report configuration belongs to the active BWP -/
  activeBwp : Bool
  /-- a DCI requesting the report has been received -/
  dciReceived : Bool
  /-- a MAC CE activation command has been received -/
  activationReceived : Bool

/-- A report of a configured kind is allowed. -/
def reportAllowed (_q : Quantity) (k : ReportKind) (c : Context) : Bool :=
  c.activeBwp &&
    match k with
    | .periodic => true
    | .semiPersistentPusch => c.dciReceived
    | .semiPersistentPucch => c.activationReceived
    | .aperiodic => c.dciReceived

/-- An event-triggered report is allowed when at least one reporting criterion is fulfilled. -/
def eventReportAllowed (criteria : List Bool) : Bool :=
  criteria.any id

/-- Without a fulfilled criterion no event-triggered report is sent. -/
theorem no_criterion_no_report (criteria : List Bool) (h : ∀ x ∈ criteria, x = false) :
    eventReportAllowed criteria = false := by
  simpa [eventReportAllowed, List.any_eq_false] using h

/-- No event-triggered report while no criterion is fulfilled (9.10.2.4.3 and related). -/
@[req "REQ-38133-9.10.2.4.3-002" "REQ-38133-9.10.3.4.3-002"
  "REQ-38133-9.10D.2.4.3-002" "REQ-38133-9.10D.3.4.3-002"]
theorem noEventReport1 (criteria : List Bool) (h : ∀ x ∈ criteria, x = false) :
    eventReportAllowed criteria = false :=
  no_criterion_no_report criteria h

/-- No event-triggered report while no criterion is fulfilled (9.13.3.4 and related). -/
@[req "REQ-38133-9.13.3.4-002" "REQ-38133-9.14.3.4-002"
  "REQ-38133-9.14.7.5-018" "REQ-38133-9.15.3.4-002"]
theorem noEventReport2 (criteria : List Bool) (h : ∀ x ∈ criteria, x = false) :
    eventReportAllowed criteria = false :=
  no_criterion_no_report criteria h

/-- No event-triggered report while no criterion is fulfilled (9.2.4.3 and related). -/
@[req "REQ-38133-9.2.4.3-002" "REQ-38133-9.2A.4-005"
  "REQ-38133-9.2B.4.3-003" "REQ-38133-9.2C.4.3-002"]
theorem noEventReport3 (criteria : List Bool) (h : ∀ x ∈ criteria, x = false) :
    eventReportAllowed criteria = false :=
  no_criterion_no_report criteria h

/-- No event-triggered report while no criterion is fulfilled (9.2D.4.3 and related). -/
@[req "REQ-38133-9.2D.4.3-002" "REQ-38133-9.3.6.3-002"
  "REQ-38133-9.3A.6.3-002" "REQ-38133-9.3B.6.3-003"]
theorem noEventReport4 (criteria : List Bool) (h : ∀ x ∈ criteria, x = false) :
    eventReportAllowed criteria = false :=
  no_criterion_no_report criteria h

/-- No event-triggered report while no criterion is fulfilled (9.3C.6.3 and related). -/
@[req "REQ-38133-9.3C.6.3-002" "REQ-38133-9.3D.6.3-002"
  "REQ-38133-9.4.2.4.3-002" "REQ-38133-9.4.3.4.3-002"]
theorem noEventReport5 (criteria : List Bool) (h : ∀ x ∈ criteria, x = false) :
    eventReportAllowed criteria = false :=
  no_criterion_no_report criteria h

/-- No event-triggered report while no criterion is fulfilled (9.4.6.2.4 and related). -/
@[req "REQ-38133-9.4.6.2.4-002" "REQ-38133-9.4.6.3.2-002"
  "REQ-38133-9.4.8.3.4.3-002" "REQ-38133-9.4.8.4.4.3-002"]
theorem noEventReport6 (criteria : List Bool) (h : ∀ x ∈ criteria, x = false) :
    eventReportAllowed criteria = false :=
  no_criterion_no_report criteria h

/-- No event-triggered report while no criterion is fulfilled (9.4A.2.4.3 and related). -/
@[req "REQ-38133-9.4A.2.4.3-003" "REQ-38133-9.4A.3.4.3-003"
  "REQ-38133-9.5.3.4-002" "REQ-38133-9.7.2.3.3-002"]
theorem noEventReport7 (criteria : List Bool) (h : ∀ x ∈ criteria, x = false) :
    eventReportAllowed criteria = false :=
  no_criterion_no_report criteria h

/-- No event-triggered report while no criterion is fulfilled (9.7.3.3.3 and related). -/
@[req "REQ-38133-9.7.3.3.3-002" "REQ-38133-9.9.5.2.3-002"]
theorem noEventReport8 (criteria : List Bool) (h : ∀ x ∈ criteria, x = false) :
    eventReportAllowed criteria = false :=
  no_criterion_no_report criteria h

/-- Reports are only sent for report configurations of the active BWP (clause 9.13). -/
@[req "REQ-38133-9.13.3-001"]
theorem activeBwp_9_13 (k : ReportKind) (c : Context) (h : c.activeBwp = false) :
    reportAllowed .l1RsrpOtherPci k c = false := by
  simp [reportAllowed, h]

/-- A periodic report needs only an active BWP (clause 9.13). -/
@[req "REQ-38133-9.13.3.1-002"]
theorem periodic_9_13 (c : Context) :
    reportAllowed .l1RsrpOtherPci .periodic c = c.activeBwp := by
  simp [reportAllowed]

/-- No semi-persistent PUSCH report without a DCI request (clause 9.13). -/
@[req "REQ-38133-9.13.3.2-002"]
theorem spPusch_9_13 (c : Context) (h : c.dciReceived = false) :
    reportAllowed .l1RsrpOtherPci .semiPersistentPusch c = false := by
  simp [reportAllowed, h]

/-- No semi-persistent PUCCH report without an activation command (clause 9.13). -/
@[req "REQ-38133-9.13.3.2-003"]
theorem spPucch_9_13 (c : Context) (h : c.activationReceived = false) :
    reportAllowed .l1RsrpOtherPci .semiPersistentPucch c = false := by
  simp [reportAllowed, h]

/-- No aperiodic report without a DCI trigger (clause 9.13). -/
@[req "REQ-38133-9.13.3.3-002"]
theorem aperiodic_9_13 (c : Context) (h : c.dciReceived = false) :
    reportAllowed .l1RsrpOtherPci .aperiodic c = false := by
  simp [reportAllowed, h]

/-- No semi-persistent PUSCH report without a DCI request (clause 9.14). -/
@[req "REQ-38133-9.14.3.2-002" "REQ-38133-9.14.7.5-009"]
theorem spPusch_9_14 (c : Context) (h : c.dciReceived = false) :
    reportAllowed .l1RsrpNeighbour .semiPersistentPusch c = false := by
  simp [reportAllowed, h]

/-- No semi-persistent PUCCH report without an activation command (clause 9.14). -/
@[req "REQ-38133-9.14.3.2-003" "REQ-38133-9.14.7.5-010"]
theorem spPucch_9_14 (c : Context) (h : c.activationReceived = false) :
    reportAllowed .l1RsrpNeighbour .semiPersistentPucch c = false := by
  simp [reportAllowed, h]

/-- No aperiodic report without a DCI trigger (clause 9.14). -/
@[req "REQ-38133-9.14.3.3-002" "REQ-38133-9.14.7.5-013"]
theorem aperiodic_9_14 (c : Context) (h : c.dciReceived = false) :
    reportAllowed .l1RsrpNeighbour .aperiodic c = false := by
  simp [reportAllowed, h]

/-- No semi-persistent PUSCH report without a DCI request (clause 9.15). -/
@[req "REQ-38133-9.15.3.2-002"]
theorem spPusch_9_15 (c : Context) (h : c.dciReceived = false) :
    reportAllowed .l1RsrpOdSsb .semiPersistentPusch c = false := by
  simp [reportAllowed, h]

/-- No semi-persistent PUCCH report without an activation command (clause 9.15). -/
@[req "REQ-38133-9.15.3.2-003"]
theorem spPucch_9_15 (c : Context) (h : c.activationReceived = false) :
    reportAllowed .l1RsrpOdSsb .semiPersistentPucch c = false := by
  simp [reportAllowed, h]

/-- No aperiodic report without a DCI trigger (clause 9.15). -/
@[req "REQ-38133-9.15.3.3-002"]
theorem aperiodic_9_15 (c : Context) (h : c.dciReceived = false) :
    reportAllowed .l1RsrpOdSsb .aperiodic c = false := by
  simp [reportAllowed, h]

/-- Reports are only sent for report configurations of the active BWP (clause 9.16). -/
@[req "REQ-38133-9.16.3-001"]
theorem activeBwp_9_16 (k : ReportKind) (c : Context) (h : c.activeBwp = false) :
    reportAllowed .cjtc k c = false := by
  simp [reportAllowed, h]

/-- No aperiodic report without a DCI trigger (clause 9.16). -/
@[req "REQ-38133-9.16.3.1-002"]
theorem aperiodic_9_16 (c : Context) (h : c.dciReceived = false) :
    reportAllowed .cjtc .aperiodic c = false := by
  simp [reportAllowed, h]

/-- No aperiodic report without a DCI trigger (clause 9.18). -/
@[req "REQ-38133-9.18.2.3.1-002" "REQ-38133-9.18.3.3.2-002"]
theorem aperiodic_9_18 (c : Context) (h : c.dciReceived = false) :
    reportAllowed .l1Cli .aperiodic c = false := by
  simp [reportAllowed, h]

/-- No semi-persistent PUSCH report without a DCI request (clause 9.5). -/
@[req "REQ-38133-9.5.3.2-002"]
theorem spPusch_9_5 (c : Context) (h : c.dciReceived = false) :
    reportAllowed .l1Rsrp .semiPersistentPusch c = false := by
  simp [reportAllowed, h]

/-- No semi-persistent PUCCH report without an activation command (clause 9.5). -/
@[req "REQ-38133-9.5.3.2-003"]
theorem spPucch_9_5 (c : Context) (h : c.activationReceived = false) :
    reportAllowed .l1Rsrp .semiPersistentPucch c = false := by
  simp [reportAllowed, h]

/-- No aperiodic report without a DCI trigger (clause 9.5). -/
@[req "REQ-38133-9.5.3.3-002"]
theorem aperiodic_9_5 (c : Context) (h : c.dciReceived = false) :
    reportAllowed .l1Rsrp .aperiodic c = false := by
  simp [reportAllowed, h]

/-- Reports are only sent for report configurations of the active BWP (clause 9.5A). -/
@[req "REQ-38133-9.5A.3-001"]
theorem activeBwp_9_5A (k : ReportKind) (c : Context) (h : c.activeBwp = false) :
    reportAllowed .l1RsrpScell k c = false := by
  simp [reportAllowed, h]

/-- A periodic report needs only an active BWP (clause 9.5A). -/
@[req "REQ-38133-9.5A.3.1-002"]
theorem periodic_9_5A (c : Context) :
    reportAllowed .l1RsrpScell .periodic c = c.activeBwp := by
  simp [reportAllowed]

/-- No semi-persistent PUSCH report without a DCI request (clause 9.5A). -/
@[req "REQ-38133-9.5A.3.2-002"]
theorem spPusch_9_5A (c : Context) (h : c.dciReceived = false) :
    reportAllowed .l1RsrpScell .semiPersistentPusch c = false := by
  simp [reportAllowed, h]

/-- No semi-persistent PUCCH report without an activation command (clause 9.5A). -/
@[req "REQ-38133-9.5A.3.2-003"]
theorem spPucch_9_5A (c : Context) (h : c.activationReceived = false) :
    reportAllowed .l1RsrpScell .semiPersistentPucch c = false := by
  simp [reportAllowed, h]

/-- No aperiodic report without a DCI trigger (clause 9.5A). -/
@[req "REQ-38133-9.5A.3.3-002"]
theorem aperiodic_9_5A (c : Context) (h : c.dciReceived = false) :
    reportAllowed .l1RsrpScell .aperiodic c = false := by
  simp [reportAllowed, h]

/-- Reports are only sent for report configurations of the active BWP (clause 9.5B). -/
@[req "REQ-38133-9.5B.3-001"]
theorem activeBwp_9_5B (k : ReportKind) (c : Context) (h : c.activeBwp = false) :
    reportAllowed .l1RsrpRedCap k c = false := by
  simp [reportAllowed, h]

/-- A periodic report needs only an active BWP (clause 9.5B). -/
@[req "REQ-38133-9.5B.3.1-003"]
theorem periodic_9_5B (c : Context) :
    reportAllowed .l1RsrpRedCap .periodic c = c.activeBwp := by
  simp [reportAllowed]

/-- No semi-persistent PUSCH report without a DCI request (clause 9.5B). -/
@[req "REQ-38133-9.5B.3.2-003"]
theorem spPusch_9_5B (c : Context) (h : c.dciReceived = false) :
    reportAllowed .l1RsrpRedCap .semiPersistentPusch c = false := by
  simp [reportAllowed, h]

/-- No semi-persistent PUCCH report without an activation command (clause 9.5B). -/
@[req "REQ-38133-9.5B.3.2-004"]
theorem spPucch_9_5B (c : Context) (h : c.activationReceived = false) :
    reportAllowed .l1RsrpRedCap .semiPersistentPucch c = false := by
  simp [reportAllowed, h]

/-- No aperiodic report without a DCI trigger (clause 9.5B). -/
@[req "REQ-38133-9.5B.3.3-003"]
theorem aperiodic_9_5B (c : Context) (h : c.dciReceived = false) :
    reportAllowed .l1RsrpRedCap .aperiodic c = false := by
  simp [reportAllowed, h]

/-- Reports are only sent for report configurations of the active BWP (clause 9.5C). -/
@[req "REQ-38133-9.5C.3-001"]
theorem activeBwp_9_5C (k : ReportKind) (c : Context) (h : c.activeBwp = false) :
    reportAllowed .l1RsrpCca k c = false := by
  simp [reportAllowed, h]

/-- A periodic report needs only an active BWP (clause 9.5C). -/
@[req "REQ-38133-9.5C.3.1-002"]
theorem periodic_9_5C (c : Context) :
    reportAllowed .l1RsrpCca .periodic c = c.activeBwp := by
  simp [reportAllowed]

/-- No semi-persistent PUSCH report without a DCI request (clause 9.5C). -/
@[req "REQ-38133-9.5C.3.2-002"]
theorem spPusch_9_5C (c : Context) (h : c.dciReceived = false) :
    reportAllowed .l1RsrpCca .semiPersistentPusch c = false := by
  simp [reportAllowed, h]

/-- No semi-persistent PUCCH report without an activation command (clause 9.5C). -/
@[req "REQ-38133-9.5C.3.2-003"]
theorem spPucch_9_5C (c : Context) (h : c.activationReceived = false) :
    reportAllowed .l1RsrpCca .semiPersistentPucch c = false := by
  simp [reportAllowed, h]

/-- No aperiodic report without a DCI trigger (clause 9.5C). -/
@[req "REQ-38133-9.5C.3.3-002"]
theorem aperiodic_9_5C (c : Context) (h : c.dciReceived = false) :
    reportAllowed .l1RsrpCca .aperiodic c = false := by
  simp [reportAllowed, h]

/-- Reports are only sent for report configurations of the active BWP (clause 9.5D). -/
@[req "REQ-38133-9.5D.3-001"]
theorem activeBwp_9_5D (k : ReportKind) (c : Context) (h : c.activeBwp = false) :
    reportAllowed .l1RsrpNtn k c = false := by
  simp [reportAllowed, h]

/-- A periodic report needs only an active BWP (clause 9.5D). -/
@[req "REQ-38133-9.5D.3.1-002"]
theorem periodic_9_5D (c : Context) :
    reportAllowed .l1RsrpNtn .periodic c = c.activeBwp := by
  simp [reportAllowed]

/-- No semi-persistent PUSCH report without a DCI request (clause 9.5D). -/
@[req "REQ-38133-9.5D.3.2-002"]
theorem spPusch_9_5D (c : Context) (h : c.dciReceived = false) :
    reportAllowed .l1RsrpNtn .semiPersistentPusch c = false := by
  simp [reportAllowed, h]

/-- No semi-persistent PUCCH report without an activation command (clause 9.5D). -/
@[req "REQ-38133-9.5D.3.2-003"]
theorem spPucch_9_5D (c : Context) (h : c.activationReceived = false) :
    reportAllowed .l1RsrpNtn .semiPersistentPucch c = false := by
  simp [reportAllowed, h]

/-- No aperiodic report without a DCI trigger (clause 9.5D). -/
@[req "REQ-38133-9.5D.3.3-002"]
theorem aperiodic_9_5D (c : Context) (h : c.dciReceived = false) :
    reportAllowed .l1RsrpNtn .aperiodic c = false := by
  simp [reportAllowed, h]

/-- Reports are only sent for report configurations of the active BWP (clause 9.5E). -/
@[req "REQ-38133-9.5E.3-001"]
theorem activeBwp_9_5E (k : ReportKind) (c : Context) (h : c.activeBwp = false) :
    reportAllowed .l1RsrpAtg k c = false := by
  simp [reportAllowed, h]

/-- A periodic report needs only an active BWP (clause 9.5E). -/
@[req "REQ-38133-9.5E.3.1-003"]
theorem periodic_9_5E (c : Context) :
    reportAllowed .l1RsrpAtg .periodic c = c.activeBwp := by
  simp [reportAllowed]

/-- No semi-persistent PUSCH report without a DCI request (clause 9.5E). -/
@[req "REQ-38133-9.5E.3.2-003"]
theorem spPusch_9_5E (c : Context) (h : c.dciReceived = false) :
    reportAllowed .l1RsrpAtg .semiPersistentPusch c = false := by
  simp [reportAllowed, h]

/-- No semi-persistent PUCCH report without an activation command (clause 9.5E). -/
@[req "REQ-38133-9.5E.3.2-004"]
theorem spPucch_9_5E (c : Context) (h : c.activationReceived = false) :
    reportAllowed .l1RsrpAtg .semiPersistentPucch c = false := by
  simp [reportAllowed, h]

/-- No aperiodic report without a DCI trigger (clause 9.5E). -/
@[req "REQ-38133-9.5E.3.3-003"]
theorem aperiodic_9_5E (c : Context) (h : c.dciReceived = false) :
    reportAllowed .l1RsrpAtg .aperiodic c = false := by
  simp [reportAllowed, h]

/-- Reports are only sent for report configurations of the active BWP (clause 9.5F). -/
@[req "REQ-38133-9.5F.3-001" "REQ-38133-9.5F.3-002"]
theorem activeBwp_9_5F (k : ReportKind) (c : Context) (h : c.activeBwp = false) :
    reportAllowed .pCriL1Rsrp k c = false := by
  simp [reportAllowed, h]

/-- A periodic report needs only an active BWP (clause 9.5F). -/
@[req "REQ-38133-9.5F.3.1-002"]
theorem periodic_9_5F (c : Context) :
    reportAllowed .pCriL1Rsrp .periodic c = c.activeBwp := by
  simp [reportAllowed]

/-- No semi-persistent PUSCH report without a DCI request (clause 9.5F). -/
@[req "REQ-38133-9.5F.3.2-002"]
theorem spPusch_9_5F (c : Context) (h : c.dciReceived = false) :
    reportAllowed .pCriL1Rsrp .semiPersistentPusch c = false := by
  simp [reportAllowed, h]

/-- No semi-persistent PUCCH report without an activation command (clause 9.5F). -/
@[req "REQ-38133-9.5F.3.2-003"]
theorem spPucch_9_5F (c : Context) (h : c.activationReceived = false) :
    reportAllowed .pCriL1Rsrp .semiPersistentPucch c = false := by
  simp [reportAllowed, h]

/-- No aperiodic report without a DCI trigger (clause 9.5F). -/
@[req "REQ-38133-9.5F.3.3-002"]
theorem aperiodic_9_5F (c : Context) (h : c.dciReceived = false) :
    reportAllowed .pCriL1Rsrp .aperiodic c = false := by
  simp [reportAllowed, h]

/-- L1-SINR reports are limited to the active BWP, unless the UE supports
`bwpOperationMeasWithoutInterrupt-r18` and the SSB is within the UE-specific CBW. -/
@[req "REQ-38133-9.8.3-001"]
def l1SinrBwpOk (activeBwp supportsWithoutInterrupt ssbWithinCbw : Bool) : Bool :=
  activeBwp || (supportsWithoutInterrupt && ssbWithinCbw)

/-- Without the capability, the active BWP rule is strict. -/
theorem l1SinrBwpOk_without_capability (activeBwp ssbWithinCbw : Bool) :
    l1SinrBwpOk activeBwp false ssbWithinCbw = activeBwp := by
  simp [l1SinrBwpOk]

/-- No semi-persistent PUSCH report without a DCI request (clause 9.8). -/
@[req "REQ-38133-9.8.3.2-002"]
theorem spPusch_9_8 (c : Context) (h : c.dciReceived = false) :
    reportAllowed .l1Sinr .semiPersistentPusch c = false := by
  simp [reportAllowed, h]

/-- No semi-persistent PUCCH report without an activation command (clause 9.8). -/
@[req "REQ-38133-9.8.3.2-003"]
theorem spPucch_9_8 (c : Context) (h : c.activationReceived = false) :
    reportAllowed .l1Sinr .semiPersistentPucch c = false := by
  simp [reportAllowed, h]

/-- No aperiodic report without a DCI trigger (clause 9.8). -/
@[req "REQ-38133-9.8.3.2-006"]
theorem aperiodic_9_8 (c : Context) (h : c.dciReceived = false) :
    reportAllowed .l1Sinr .aperiodic c = false := by
  simp [reportAllowed, h]

/-- Reports are only sent for report configurations of the active BWP (clause 9.8D). -/
@[req "REQ-38133-9.8D.3-001"]
theorem activeBwp_9_8D (k : ReportKind) (c : Context) (h : c.activeBwp = false) :
    reportAllowed .l1SinrNtn k c = false := by
  simp [reportAllowed, h]

/-- No semi-persistent PUSCH report without a DCI request (clause 9.8D). -/
@[req "REQ-38133-9.8D.3.2-002"]
theorem spPusch_9_8D (c : Context) (h : c.dciReceived = false) :
    reportAllowed .l1SinrNtn .semiPersistentPusch c = false := by
  simp [reportAllowed, h]

/-- No semi-persistent PUCCH report without an activation command (clause 9.8D). -/
@[req "REQ-38133-9.8D.3.2-003"]
theorem spPucch_9_8D (c : Context) (h : c.activationReceived = false) :
    reportAllowed .l1SinrNtn .semiPersistentPucch c = false := by
  simp [reportAllowed, h]

/-- No aperiodic report without a DCI trigger (clause 9.8D). -/
@[req "REQ-38133-9.8D.3.3-002"]
theorem aperiodic_9_8D (c : Context) (h : c.dciReceived = false) :
    reportAllowed .l1SinrNtn .aperiodic c = false := by
  simp [reportAllowed, h]

end FiveGLean.TS38133.ReportingRules
