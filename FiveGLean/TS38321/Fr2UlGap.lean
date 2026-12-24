/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.RestCommon

/-!
# TS 38.321 clause 5.30: FR2 UL gap

In plain words: a UE with a single FR2 antenna panel set may be configured with uplink gaps
(`ul-GapFR2-Config`) during which it cannot transmit, for example to measure. During such a gap
the MAC entity only lets through the most important uplink transmissions: PRACH preambles, Msg3
or the MSGA payload, configured grant UL-SCH, mode-B UE-initiated CSI reports, the first valid
CSI or L1 RSRP report during SCell activation (if the colliding gap starts at least 10 ms after
the activation command), and PUCCH for scheduling requests, UE initiated report indication and
link recovery requests. Everything else is not transmitted.

Main theorems: `fr2GapPermits_outside`, `fr2GapPermits_allowed`, `fr2GapPermits_dynamicUlSch`.
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Spec

/-- Uplink transmissions, as far as the clause distinguishes them. -/
inductive Fr2UlTx where
  /-- PRACH preamble (clauses 5.1.2 and 5.1.2a). -/
  | prach
  /-- UL-SCH for Msg3 or the MSGA payload (clause 5.4.2.2). -/
  | msg3OrMsgAPayload
  /-- UL-SCH for a configured grant. -/
  | ulSchConfiguredGrant
  | modeBUeInitiatedCsiReport
  /-- A CSI report with the CQI index `cqi` during SCell activation; `msSinceActivation`: the time
  between the UL gap colliding with the report and the slot where the SCell activation MAC CE or
  CSI report activation command is received. -/
  | csiReportDuringActivation (cqi msSinceActivation : Nat)
  /-- An L1 RSRP report during SCell activation; `lowest`: the lowest L1 RSRP value. -/
  | l1RsrpReportDuringActivation (lowest : Bool) (msSinceActivation : Nat)
  /-- PUCCH for SR, UE Initiated Report Indication or link recovery request. -/
  | pucchSrUeInitiatedLrr
  /-- Any other UL-SCH transmission (dynamic grant). -/
  | ulSchDynamic
  /-- Any other PUCCH, SRS or other uplink transmission. -/
  | other
  deriving Repr, DecidableEq

/-- Whether the FR2 UL gap restricts the transmissions of a Serving Cell: FR2 single CC and
intra-band CA, or FR2 inter-band CA where the UE does not support `tx-Support-UL-GapFR2`. -/
def fr2GapRestricts (singleCcOrIntraBand interBandCa txSupportUlGapFr2 : Bool) : Bool :=
  singleCcOrIntraBand || (interBandCa && !txSupportUlGapFr2)

/-- The transmissions the MAC entity performs during the gap (`true`). -/
def Fr2UlTx.allowedInGap : Fr2UlTx → Bool
  | .prach | .msg3OrMsgAPayload | .ulSchConfiguredGrant | .modeBUeInitiatedCsiReport
  | .pucchSrUeInitiatedLrr => true
  | .csiReportDuringActivation cqi ms => decide (cqi ≠ 0) && decide (10 ≤ ms)
  | .l1RsrpReportDuringActivation lowest ms => !lowest && decide (10 ≤ ms)
  | .ulSchDynamic | .other => false

/-- During the FR2 UL gap the MAC entity only performs the allowed transmissions on the Serving
Cells the gap restricts (`fr2GapRestricts`); outside the gap or on other cells nothing is
blocked. -/
@[req "REQ-38321-5.30-001"]
def fr2GapPermits (inGap singleCcOrIntraBand interBandCa txSupportUlGapFr2 : Bool)
    (tx : Fr2UlTx) : Bool :=
  if inGap && fr2GapRestricts singleCcOrIntraBand interBandCa txSupportUlGapFr2 then
    tx.allowedInGap
  else true

theorem fr2GapPermits_outside (single inter support : Bool) (tx : Fr2UlTx) :
    fr2GapPermits false single inter support tx = true := by
  simp [fr2GapPermits]

theorem fr2GapPermits_unrestricted (inGap single inter support : Bool) (tx : Fr2UlTx)
    (h : fr2GapRestricts single inter support = false) :
    fr2GapPermits inGap single inter support tx = true := by
  simp [fr2GapPermits, h]

theorem fr2GapPermits_allowed (tx : Fr2UlTx) (h : tx.allowedInGap = true)
    (g single inter support : Bool) : fr2GapPermits g single inter support tx = true := by
  unfold fr2GapPermits; split <;> simp [h]

/-- During the gap, on a restricted Serving Cell, the PRACH preamble, Msg3 or the
MSGA payload, configured grant UL-SCH and the mode-B UE-initiated CSI report are
transmitted. -/
@[req "REQ-38321-5.30-002" "REQ-38321-5.30-003" "REQ-38321-5.30-004" "REQ-38321-5.30-005"]
theorem fr2GapPermits_access_cg_modeB (single inter support : Bool)
    (hr : fr2GapRestricts single inter support = true) :
    ∀ tx ∈ [Fr2UlTx.prach, .msg3OrMsgAPayload, .ulSchConfiguredGrant, .modeBUeInitiatedCsiReport],
      fr2GapPermits true single inter support tx = true := by
  simp [fr2GapPermits, hr, Fr2UlTx.allowedInGap]

/-- During the gap, on a restricted Serving Cell, a CSI report during SCell
activation is transmitted exactly when its CQI index is not zero and at least
10 ms separate the colliding gap from the activation command. -/
@[req "REQ-38321-5.30-006"]
theorem fr2GapPermits_csi_iff (single inter support : Bool)
    (hr : fr2GapRestricts single inter support = true) (cqi ms : Nat) :
    fr2GapPermits true single inter support (.csiReportDuringActivation cqi ms) = true ↔
      cqi ≠ 0 ∧ 10 ≤ ms := by
  simp [fr2GapPermits, hr, Fr2UlTx.allowedInGap]

/-- The same for an L1 RSRP report: not the lowest value, and at least 10 ms. -/
@[req "REQ-38321-5.30-007"]
theorem fr2GapPermits_l1Rsrp_iff (single inter support : Bool)
    (hr : fr2GapRestricts single inter support = true) (lowest : Bool) (ms : Nat) :
    fr2GapPermits true single inter support (.l1RsrpReportDuringActivation lowest ms) = true ↔
      lowest = false ∧ 10 ≤ ms := by
  simp [fr2GapPermits, hr, Fr2UlTx.allowedInGap]

/-- During the gap, on a restricted Serving Cell, PUCCH for SR, UE Initiated Report
Indication or link recovery request is transmitted. -/
@[req "REQ-38321-5.30-008"]
theorem fr2GapPermits_pucch (single inter support : Bool)
    (hr : fr2GapRestricts single inter support = true) :
    fr2GapPermits true single inter support .pucchSrUeInitiatedLrr = true := by
  simp [fr2GapPermits, hr, Fr2UlTx.allowedInGap]

theorem fr2GapPermits_dynamicUlSch :
    fr2GapPermits true true false false .ulSchDynamic = false := rfl

/-- A CSI report with CQI index 0 is never let through during the gap. -/
theorem fr2GapPermits_csi_zero (ms : Nat) :
    fr2GapPermits true true false false (.csiReportDuringActivation 0 ms) = false := by
  simp [fr2GapPermits, fr2GapRestricts, Fr2UlTx.allowedInGap]

end FiveGLean.TS38321
