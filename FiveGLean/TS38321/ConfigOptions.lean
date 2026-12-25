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
`cellDtxOperates_iff`, `l1Evaluate_filtered`, `cltmTargetConfig_l3_before_reset`.
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Spec

/-! ## 5.19: data inactivity monitoring is optional and for RRC_CONNECTED -/

/-- The configuration of the data inactivity monitoring: the timer is only configured by RRC for a
UE in RRC_CONNECTED; otherwise there is no monitoring. -/
@[req "REQ-38321-5.19-001"]
def diConfigFor (rrcConnected : Bool) (rrcConfiguredTimer : Option Nat) : DiConfig :=
  { dataInactivityTimer := if rrcConnected then rrcConfiguredTimer else none }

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
def lbtFailureIndication (lbtPerformed channelOccupied : Bool) : Bool := lbtPerformed && channelOccupied

/-- What the lower layers do with a transmission. -/
inductive LowerLayerTransmission where
  | performed
  | notPerformed
  deriving Repr, DecidableEq

/-- The lower layer may perform an LBT procedure: the transmission is not performed by the lower
layers when it did and the channel is identified as occupied (clause 5.21.1). -/
@[req "REQ-38321-5.21.1-001"]
def lbtTransmissionByLowerLayers (lowerLayerPerformsLbt channelIdentifiedAsOccupied : Bool) :
    LowerLayerTransmission :=
  if lbtFailureIndication lowerLayerPerformsLbt channelIdentifiedAsOccupied then .notPerformed
  else .performed

theorem lbtFailureIndication_none (b : Bool) : lbtFailureIndication false b = false := rfl

theorem lbtTransmission_iff (p o : Bool) :
    lbtTransmissionByLowerLayers p o = .notPerformed ↔ (p = true ∧ o = true) := by
  cases p <;> cases o <;> simp [lbtTransmissionByLowerLayers, lbtFailureIndication]

/-- For each activated Serving Cell configured with `lbt-FailureRecoveryConfig`: the reaction to
an LBT failure indication received from the lower layers (timer, `LBT_COUNTER` and trigger of
consistent LBT failure, clause 5.21.2). -/
@[req "REQ-38321-5.21.2-003" "REQ-38321-5.21.2-004" "REQ-38321-5.21.2-005"]
def lbtServingCellOnIndication (activatedServingCell : Bool)
    (lbtFailureRecoveryConfig : Option LbtConfig) (s : LbtState)
    (lbtFailureIndicationReceivedFromLowerLayers : Bool) :
    LbtState × List (TimerCmd LbtTimer) × List LbtOutput :=
  match lbtFailureRecoveryConfig with
  | some c =>
    if activatedServingCell && lbtFailureIndicationReceivedFromLowerLayers then lbtOnFailure c s
    else (s, [], [])
  | none => (s, [], [])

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

/-- The small data transmission procedure only exists when RRC configured the MAC entity with SDT
(and initiates it for MO-SDT or MT-SDT): then the conditions of the clause are evaluated and the
result is indicated to upper layers. A MAC entity that is not configured with SDT runs no
procedure and indicates nothing (the text gives the "conditions not fulfilled" indication only to
a procedure that RRC initiated, AMB-9524). -/
@[req "REQ-38321-5.27.1-001"]
def sdtDecideOpt (cfg : Option SdtConfig) (f : SdtFacts) : Option SdtResult :=
  match cfg with
  | none => none
  | some c => some (sdtDecide c f)

theorem sdtDecideOpt_unconfigured (f : SdtFacts) : sdtDecideOpt none f = none := rfl

theorem sdtDecideOpt_configured (c : SdtConfig) (f : SdtFacts) : sdtDecideOpt (some c) f = some (sdtDecide c f) := rfl

/-! ## 5.34.1: cell DTX and cell DRX patterns are per Serving Cell and optional -/

/-- Cell DTX operates on a Serving Cell when it is activated, the cell DTX is configured and
activated: then the MAC entity may monitor the PDCCH and configured downlink assignments as
specified in 5.34.2. -/
@[req "REQ-38321-5.34.1-002"]
def cellDtxOperates (cellActivated : Bool) (s : CellDtxDrxState) : Bool :=
  cellActivated && s.ty.any (·.hasDtx) && s.dtxActive

/-- Cell DRX operates on a Serving Cell when it is activated, the cell DRX is configured and
activated: then the MAC entity may transmit configured uplink grants and Scheduling Requests as
specified in 5.34.3. -/
@[req "REQ-38321-5.34.1-004"]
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
@[req "REQ-38321-5.35.1-003" "REQ-38321-5.35.1-004" "REQ-38321-5.35.1-006" "REQ-38321-5.35.1-007"]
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

/-- Every RS the applicable computation selects belongs to the LTM resource configuration that
`ltm-ResourcesForChannelMeasurement` designates (the RSs of another resource configuration are
never measured for the event). -/
theorem L1Applicability.applicable_measurable (a : L1Applicability) (x : Nat × Nat)
    (h : x ∈ a.applicable.2) :
    ∃ cands, a.resourceConfigs.lookup a.resourcesForChannelMeasurement = some cands ∧
      ∃ rs, (x.1, rs) ∈ cands ∧ x.2 ∈ rs := by
  unfold L1Applicability.applicable at h
  dsimp only at h
  split at h
  · simp only [List.mem_flatMap, List.mem_filter, List.mem_map] at h
    obtain ⟨cc, ⟨hcc, _⟩, rr, hr, he⟩ := h
    unfold L1Applicability.candidateRs at hcc
    cases hl : a.resourceConfigs.lookup a.resourcesForChannelMeasurement with
    | none => simp [hl] at hcc
    | some cands =>
      simp only [hl, Option.getD_some] at hcc
      obtain ⟨e1, e2⟩ := Prod.mk.inj he
      exact ⟨cands, rfl, cc.2, by rw [← e1]; exact hcc, by rw [← e2]; exact hr⟩
  · simp at h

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
of the selected candidate, indicated to upper layers when the event triggers (5.36.3); for an L3
event the MAC entity acquires it from upper layers, if any, only when the MAC reset operation of
clause 5.12 is performed as requested by upper layers due to the execution of the conditional LTM
cell switch (`macReset`). -/
@[req "REQ-38321-5.36.3-003"]
def cltmTargetConfig (t : CltmTrigger) (es : List CltmL1Entry) (pick : Nat) (macReset : Bool)
    (fromUpper : Option Nat) : Option Nat :=
  match t with
  | .l1 => (cltmSelect es pick).map targetConfigId
  | .l3 => if macReset then fromUpper else none

/-- Before the MAC reset of the cell switch, an L3 event has no Target Configuration ID. -/
theorem cltmTargetConfig_l3_before_reset (es : List CltmL1Entry) (pick : Nat) (u : Option Nat) :
    cltmTargetConfig .l3 es pick false u = none := rfl

/-- After the MAC reset, an L3 event takes the identifier from upper layers. -/
theorem cltmTargetConfig_l3_after_reset (es : List CltmL1Entry) (pick : Nat) (u : Option Nat) :
    cltmTargetConfig .l3 es pick true u = u := rfl

theorem cltmTargetConfig_l1 (es : List CltmL1Entry) (pick c : Nat) (r : Bool) (u : Option Nat)
    (h : cltmSelect es pick = some c) :
    cltmTargetConfig .l1 es pick r u = some (c - 1) := by
  simp [cltmTargetConfig, h, targetConfigId]

/-- What the MAC entity indicates to upper layers in the conditional LTM execution. -/
inductive CltmUpperIndication where
  /-- The event for the LTM cell switch procedure is triggered, for this Target Configuration ID. -/
  | ltmEventTriggered (targetConfigurationId : Nat)
  deriving Repr, DecidableEq

/-- The indication to upper layers when the conditional LTM event is satisfied based on L1
measurements (clause 5.36.3); nothing is indicated for an L3 event. -/
def cltmIndicateToUpperLayers (t : CltmTrigger) (es : List CltmL1Entry) (pick : Nat) :
    Option CltmUpperIndication :=
  match t with
  | .l1 => (cltmSelect es pick).map fun c => .ltmEventTriggered (targetConfigId c)
  | .l3 => none

/-- If the event is satisfied based on L1 measurements, the MAC entity indicates to upper layers
that the event for the LTM cell switch procedure is triggered, with the Target Configuration ID
equal to the `ltm-CandidateId` of the satisfied candidate minus 1 (clause 5.36.3). -/
@[req "REQ-38321-5.36.3-002"]
theorem cltmIndicate_l1_event (es : List CltmL1Entry) (pick : Nat) (h : pick ∈ cltmFulfilled es) :
    cltmIndicateToUpperLayers .l1 es pick = some (.ltmEventTriggered (pick - 1)) := by
  simp [cltmIndicateToUpperLayers, cltmSelect, h, targetConfigId]

/-! ## Examples -/

#guard cltmTargetConfig .l3 [] 0 false (some 4) == none
#guard cltmTargetConfig .l3 [] 0 true (some 4) == some 4
#guard cltmTargetConfig .l3 [] 0 true none == none
#guard cltmTargetConfig .l1 [{ candidateId := 3, fulfilledForTtt := true }] 3 false none == some 2

end FiveGLean.TS38321
