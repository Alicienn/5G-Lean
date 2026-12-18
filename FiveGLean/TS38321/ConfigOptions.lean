/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.DataInactivity
import FiveGLean.TS38321.Lbt
import FiveGLean.TS38321.Sdt
import FiveGLean.TS38321.CellEnergySaving
import FiveGLean.TS38321.L1Meas
import FiveGLean.TS38321.Ltm

/-!
# TS 38.321 clauses 5.19 to 5.36: what RRC configures decides whether a procedure runs

In plain words: several procedures of the second half of the specification only exist when RRC
configures them: data inactivity monitoring, the consistent LBT failure recovery, the small data
transmission, the cell DTX and cell DRX patterns, and the L1 measurement reporting for LTM. This
module states that explicitly (without configuration nothing happens; with it the procedure
modelled elsewhere applies), the contents of the L1 measurement report that the network may ask
for, the rule that evaluation uses the layer 1 filtered result, and where the target configuration
of a conditional LTM cell switch comes from.

Main theorems: `diConfigFor_not_connected`, `lbtHandleOpt_unconfigured`,
`cellDtxOperates_iff`, `l1Evaluate_filtered`, `cltmTargetConfig_l3`.
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Spec

/-! ## 5.19: data inactivity monitoring is optional and for RRC_CONNECTED -/

/-- The configuration of the data inactivity monitoring: the timer is only configured by RRC for a
UE in RRC_CONNECTED; otherwise there is no monitoring. -/
@[req "REQ-38321-5.19-001"]
def diConfigFor (rrcConnected : Bool) (timer : Option Nat) : DiConfig :=
  { dataInactivityTimer := if rrcConnected then timer else none }

theorem diConfigFor_not_connected (t : Option Nat) : (diConfigFor false t).dataInactivityTimer = none := rfl

/-- Out of RRC_CONNECTED no received or transmitted SDU starts the timer. -/
theorem diConfigFor_not_connected_idle (t : Option Nat) (ctx : TCtx DiTimer) (e : DiInput) :
    (diHandle (diConfigFor false t) ctx () (.input e)).2.1 = [] :=
  diHandle_unconfigured _ ctx e rfl

/-- In RRC_CONNECTED with a configured timer, a DTCH SDU that is received starts it. -/
theorem diConfigFor_connected_starts (v : Nat) (ctx : TCtx DiTimer) :
    (diHandle (diConfigFor true (some v)) ctx () (.input (.received .dtch))).2.1
      = [.start .dataInactivityTimer v] :=
  diHandle_rx_restarts _ ctx _ v rfl rfl

/-! ## 5.21: LBT by the lower layers -/

/-- The lower layer may perform LBT before a transmission; the transmission is not performed if
the channel is occupied, and then an LBT failure indication is sent to the MAC entity. Without LBT
there is no failure indication. -/
@[req "REQ-38321-5.21.1-001"]
def lbtFailureIndication (lbtPerformed channelOccupied : Bool) : Bool := lbtPerformed && channelOccupied

/-- The transmission is performed unless LBT was performed and the channel was occupied. -/
def lbtTransmissionPerformed (lbtPerformed channelOccupied : Bool) : Bool :=
  !lbtFailureIndication lbtPerformed channelOccupied

theorem lbtFailureIndication_none (b : Bool) : lbtFailureIndication false b = false := rfl

theorem lbtTransmission_iff (p o : Bool) :
    lbtTransmissionPerformed p o = false ↔ (p = true ∧ o = true) := by
  cases p <;> cases o <;> simp [lbtTransmissionPerformed, lbtFailureIndication]

/-- The consistent LBT failure recovery only exists when RRC configured it for the Serving Cell
(`lbt-FailureRecoveryConfig`); without it, LBT failure indications are ignored. -/
@[req "REQ-38321-5.21.2-001"]
def lbtHandleOpt (cfg : Option LbtConfig) (ctx : TCtx LbtTimer) (s : LbtState) :
    TEvent LbtInput LbtTimer → LbtState × List (TimerCmd LbtTimer) × List LbtOutput :=
  match cfg with
  | none => fun _ => (s, [], [])
  | some c => lbtHandle c ctx s

theorem lbtHandleOpt_unconfigured (ctx : TCtx LbtTimer) (s : LbtState) (e : TEvent LbtInput LbtTimer) :
    lbtHandleOpt none ctx s e = (s, [], []) := rfl

theorem lbtHandleOpt_configured (c : LbtConfig) (ctx : TCtx LbtTimer) (s : LbtState) (e : TEvent LbtInput LbtTimer) :
    lbtHandleOpt (some c) ctx s e = lbtHandle c ctx s e := rfl

/-! ## 5.27.1: SDT is optional -/

/-- The small data transmission procedure is initiated by RRC for MO-SDT or MT-SDT only when the
MAC entity is configured with SDT; otherwise the conditions are not fulfilled. -/
@[req "REQ-38321-5.27.1-001"]
def sdtDecideOpt (cfg : Option SdtConfig) (f : SdtFacts) : SdtResult :=
  match cfg with
  | none => .notFulfilled
  | some c => sdtDecide c f

theorem sdtDecideOpt_unconfigured (f : SdtFacts) : sdtDecideOpt none f = .notFulfilled := rfl

theorem sdtDecideOpt_configured (c : SdtConfig) (f : SdtFacts) : sdtDecideOpt (some c) f = sdtDecide c f := rfl

/-! ## 5.34.1: cell DTX and cell DRX patterns are per Serving Cell and optional -/

/-- Cell DTX operates on a Serving Cell when it is activated, the cell DTX is configured and
activated: then the MAC entity may monitor the PDCCH and configured downlink assignments as
specified in 5.34.2. -/
@[req "REQ-38321-5.34.1-001" "REQ-38321-5.34.1-002"]
def cellDtxOperates (cellActivated : Bool) (s : CellDtxDrxState) : Bool :=
  cellActivated && s.ty.any (·.hasDtx) && s.dtxActive

/-- Cell DRX operates on a Serving Cell when it is activated, the cell DRX is configured and
activated: then the MAC entity may transmit configured uplink grants and Scheduling Requests as
specified in 5.34.3. -/
@[req "REQ-38321-5.34.1-003" "REQ-38321-5.34.1-004"]
def cellDrxOperates (cellActivated : Bool) (s : CellDtxDrxState) : Bool :=
  cellActivated && s.ty.any (·.hasDrx) && s.drxActive

/-- For a well-formed state the configured type is implied by the activation. -/
theorem cellDtxOperates_iff (a : Bool) (s : CellDtxDrxState) (h : s.Wf) :
    cellDtxOperates a s = (a && s.dtxActive) := by
  have h1 := h.1
  unfold cellDtxOperates
  cases a <;> cases hd : s.dtxActive <;> simp_all

theorem cellDrxOperates_iff (a : Bool) (s : CellDtxDrxState) (h : s.Wf) :
    cellDrxOperates a s = (a && s.drxActive) := by
  have h1 := h.2
  unfold cellDrxOperates
  cases a <;> cases hd : s.drxActive <;> simp_all

/-- A Serving Cell with no cell DTX/DRX configuration has no operation. -/
theorem cellDtxDrx_unconfigured (a : Bool) :
    cellDtxOperates a {} = false ∧ cellDrxOperates a {} = false := by
  simp [cellDtxOperates, cellDrxOperates]

/-- An unconfigured cell never starts the on-duration timer. -/
theorem cellDtxDrx_unconfigured_idle (p : CellDtxDrxParams) (ctx : TCtx CellDtxDrxTimer) (n : Nat) :
    cellDtxDrxHandle p ctx {} (.input (.subframe n)) = ({}, [], []) := by
  simp [cellDtxDrxHandle]

/-! ## 5.35.1: the contents of the L1 measurement report -/

/-- What the network configures the UE to report (clause 5.35.1): per SS/PBCH block the
measurement result and the SSBRI; per CSI-RS resource the measurement result and the CRI. -/
structure L1MeasReportContent where
  ssbResults : Bool := false
  ssbri : Bool := false
  csiRsResults : Bool := false
  cri : Bool := false
  deriving Repr, DecidableEq

/-- One item of the measurement information of the report. -/
inductive L1MeasReportItem where
  | ssbResult (ssb : Nat) (value : Int)
  | ssbIndicator (ssb : Nat)
  | csiRsResult (rs : Nat) (value : Int)
  | csiRsIndicator (rs : Nat)
  deriving Repr, DecidableEq

/-- The items the UE reports for the measured SS/PBCH blocks and CSI-RS resources (`index`,
`value`). -/
@[req "REQ-38321-5.35.1-002" "REQ-38321-5.35.1-003" "REQ-38321-5.35.1-004"
  "REQ-38321-5.35.1-005" "REQ-38321-5.35.1-006" "REQ-38321-5.35.1-007"]
def L1MeasReportContent.items (c : L1MeasReportContent) (ssb csi : List (Nat × Int)) : List L1MeasReportItem :=
  (if c.ssbResults then ssb.map fun (i, v) => .ssbResult i v else []) ++
  (if c.ssbri then ssb.map fun (i, _) => .ssbIndicator i else []) ++
  (if c.csiRsResults then csi.map fun (i, v) => .csiRsResult i v else []) ++
  (if c.cri then csi.map fun (i, _) => .csiRsIndicator i else [])

/-- Nothing configured, nothing reported. -/
theorem L1MeasReportContent.items_default (ssb csi : List (Nat × Int)) :
    ({} : L1MeasReportContent).items ssb csi = [] := by
  simp [L1MeasReportContent.items]

/-- Only the configured kind of information is reported: with SSB reporting only, there is no
CSI-RS item. -/
theorem L1MeasReportContent.items_ssb_only (ssb csi : List (Nat × Int)) :
    ({ ssbResults := true, ssbri := true } : L1MeasReportContent).items ssb csi
      = (ssb.map fun (i, v) => L1MeasReportItem.ssbResult i v) ++ (ssb.map fun (i, _) => L1MeasReportItem.ssbIndicator i) := by
  simp [L1MeasReportContent.items]

/-- What the network configures the UE to measure: the serving cell and/or the LTM candidate
cells, for the event triggered report or the L1 based conditional LTM. -/
structure L1MeasConfig where
  servingCell : Bool := false
  candidateCells : Bool := false
  eventTriggeredReport : Bool := false
  conditionalLtm : Bool := false
  deriving Repr, DecidableEq

/-- L1 beam level measurements are performed for the configured cells, by an RRC_CONNECTED UE, in
accordance with the event triggered configuration or the conditional LTM execution condition. -/
@[req "REQ-38321-5.35.1-001"]
def L1MeasConfig.cells (c : L1MeasConfig) (rrcConnected : Bool) (serving : Nat) (cands : List Nat) :
    List Nat :=
  if rrcConnected && (c.eventTriggeredReport || c.conditionalLtm) then
    (if c.servingCell then [serving] else []) ++ (if c.candidateCells then cands else [])
  else []

theorem L1MeasConfig.cells_idle (c : L1MeasConfig) (s : Nat) (cs : List Nat) :
    c.cells false s cs = [] := by simp [L1MeasConfig.cells]

/-- `ltm-ResourcesForChannelMeasurement` contains the RSs of the LTM candidate cells that may be
measured for the event: every RS the applicable computation selects belongs to it. -/
@[req "REQ-38321-5.35.1-008"]
def L1Applicability.measurableRs (a : L1Applicability) : List (Nat × Nat) :=
  a.candidateRs.flatMap fun c => c.2.map fun r => (c.1, r)

theorem L1Applicability.applicable_measurable (a : L1Applicability) (x : Nat × Nat)
    (h : x ∈ a.applicable.2) : x ∈ a.measurableRs := by
  unfold L1Applicability.applicable at h
  unfold L1Applicability.measurableRs
  dsimp only at h
  by_cases hc : (a.eventLtm3 || a.eventLtm4 || a.eventLtm5) = true
  · rw [if_pos hc] at h
    simp only [List.mem_flatMap, List.mem_filter, List.mem_map] at h ⊢
    obtain ⟨cc, ⟨hcc, _⟩, rr, hr, he⟩ := h
    exact ⟨cc, hcc, rr, hr, he⟩
  · rw [if_neg hc] at h
    simp at h

/-! ## 5.35.2: evaluation uses the layer 1 filtered result -/

/-- A measurement result of an RS: the raw sample and the result after layer 1 filtering. -/
structure L1Sample where
  raw : Int
  filtered : Int
  deriving Repr, DecidableEq

/-- The result used for the evaluation of the reporting criteria, the measurement reporting and
the execution condition is the one after layer 1 filtering. -/
@[req "REQ-38321-5.35.2-001" "REQ-38321-5.35.2-002"]
def L1Sample.used (s : L1Sample) : Int := s.filtered

/-- Event LTM2 (serving cell becomes worse than the threshold) evaluated on the filtered result. -/
def ltm2EnterSample (p : LtmEventParams) (s : L1Sample) : Bool := ltm2Enter p s.used
/-- Event LTM3 on filtered results. -/
def ltm3EnterSample (p : LtmEventParams) (n s : L1Sample) : Bool := ltm3Enter p n.used s.used

theorem l1Evaluate_filtered (p : LtmEventParams) (s : L1Sample) (raw : Int) :
    ltm2EnterSample p s = ltm2EnterSample p { s with raw := raw } := rfl

/-! ## 5.36: conditional LTM trigger and target configuration -/

/-- Conditional LTM may use L1 or L3 measurements for the cell switch conditions: the trigger is
the L1 event when a candidate is fulfilled, otherwise the L3 event indicated by upper layers. -/
@[req "REQ-38321-5.36.1-001"]
def cltmTrigger (es : List CltmL1Entry) (l3Indicated : Bool) : Option CltmTrigger :=
  if cltmFulfilled es ≠ [] then some .l1 else if l3Indicated then some .l3 else none

theorem cltmTrigger_none (es : List CltmL1Entry) : cltmTrigger es false = none ∨ cltmTrigger es false = some .l1 := by
  unfold cltmTrigger; split <;> simp

theorem cltmTrigger_l3 (es : List CltmL1Entry) (h : cltmFulfilled es = []) : cltmTrigger es true = some .l3 := by
  simp [cltmTrigger, h]

/-- The Target Configuration ID of the switch: for an L1 event it is the `ltm-CandidateId` minus 1
of the selected candidate (5.36.3); for an L3 event the MAC entity acquires it from upper layers,
if any, after the MAC reset. -/
@[req "REQ-38321-5.36.3-003"]
def cltmTargetConfig (t : CltmTrigger) (es : List CltmL1Entry) (pick : Nat) (fromUpper : Option Nat) :
    Option Nat :=
  match t with
  | .l1 => (cltmSelect es pick).map targetConfigId
  | .l3 => fromUpper

theorem cltmTargetConfig_l3 (es : List CltmL1Entry) (pick : Nat) (u : Option Nat) :
    cltmTargetConfig .l3 es pick u = u := rfl

theorem cltmTargetConfig_l1 (es : List CltmL1Entry) (pick c : Nat) (h : cltmSelect es pick = some c) :
    cltmTargetConfig .l1 es pick none = some (c - 1) := by
  simp [cltmTargetConfig, h, targetConfigId]

end FiveGLean.TS38321
