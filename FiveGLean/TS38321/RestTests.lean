/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.DrxMbs
import FiveGLean.TS38321.CeProcedures
import FiveGLean.TS38321.CeQueries
import FiveGLean.TS38321.Ltm
import FiveGLean.TS38321.DataInactivity
import FiveGLean.TS38321.Positioning
import FiveGLean.TS38321.Lbt
import FiveGLean.TS38321.Sdt
import FiveGLean.TS38321.ScgActivation
import FiveGLean.TS38321.Fr2UlGap
import FiveGLean.TS38321.RachlessHo
import FiveGLean.TS38321.CellEnergySaving
import FiveGLean.TS38321.L1Meas

/-!
# TS 38.321 tests for clause 5.18 and clauses 5.19 to 5.36

`#guard` runs for the executable models of the later procedures: the handling of MAC control
elements, the queries sent by the UE, LTM and conditional LTM, data inactivity, positioning, LBT
failure recovery, SDT, SCG activation, the FR2 UL gap, the RACH-less handover, cell DTX/DRX and the
event triggered L1 measurement report.
-/

namespace FiveGLean.TS38321.Tests

open FiveGLean.Core FiveGLean.TS38321

/-! ## 5.18: reception -/

#guard onCe (.tciStateIndicationPdcch default) == [.lower (.tciStateIndicationPdcch default)]
#guard onCe (.spSrsActivationDeactivation default) == [.lower (.spSrsActivationDeactivation default)]
#guard onCe (.timingDelta { tdelta := 5 }) == [.applyTdelta 5]
#guard onCe (.case7TimingAdvanceOffset { tOffset2 := 7 }) == [.applyToffset2 7]
#guard onCe (.recommendedBitRate { lcid := 4, ulDl := 1, bitRate := 20, x := 0 }) == [.recommendedBitRate 4 true 20]
#guard onCe (.recommendedBitRate { lcid := 4, ulDl := 0, bitRate := 20, x := 0 }) == [.recommendedBitRate 4 false 20]
#guard onCe (.onDemandSsbActivationDeactivationOneOctet default) ==
  [.upper (.onDemandSsbActivationDeactivationOneOctet default),
   .lower (.onDemandSsbActivationDeactivationOneOctet default)]
#guard onCe (.ulRateControl default) == [.upper (.ulRateControl default)]
#guard onCe (.dlTxPowerAdjustment default) == [.iabApply (.dlTxPowerAdjustment default)]
#guard onCe (.ncrAccessLinkBeamIndication default) == [.ncrFwdApply (.ncrAccessLinkBeamIndication default)]
-- a control element outside clause 5.18, a sent-only query and the elements with their own handler
#guard onCe (.shortBsr default) == []
#guard onCe (.desiredGuardSymbols default) == []
#guard onCe (.ltmCellSwitchCommand default) == []
#guard (Ce.timingDelta { tdelta := 0 }).kind.clause518 == some "5.18.18"
#guard (Ce.shortBsr default).kind.clause518 == none
#guard CeKind.ltmCellSwitchCommand.clause518 == some "5.18.35"
#guard CeKind.candidateCellTciStatesActivationDeactivation.clause518 == some "5.18.36"
#guard CeKind.onDemandSsbActivationDeactivationFourOctets.clause518 == some "5.18.42"
-- PSI-based SDU discard: D0 and D2 set, DRBs 3, 5 and 9 configured (D_i follows the DRB order)
#guard psiEffects { psiDrbConfigured := fun i => i == 3 || i == 5 || i == 9 } { d := 0b101 } ==
  [.indicateDiscardToUpperLayers 3 true, .indicateDiscardToUpperLayers 5 false,
   .indicateDiscardToUpperLayers 9 true]
#guard psiEffects {} { d := 0xFF } == []

/-! ## 5.18.35, 5.18.36, 5.18.38: LTM -/

def ltmCmd : LtmCmd := { targetConfigId := 2, timingAdvance := 100, tciStateId := 9, srConfigId := some 1 }

#guard onLtmCellSwitch { macReset := true, ueBasedTaMeasured := false, scg := false } ltmCmd ==
  [.indicateTriggeredToUpperLayers 2 none, .processTa 100, .rachLessOngoing, .srConfig 1, .lowerTci 9 none]
#guard onLtmCellSwitch { macReset := true, ueBasedTaMeasured := false, scg := true } ltmCmd ==
  [.indicateTriggeredToUpperLayers 2 none, .processTa 100, .rachLessOngoing, .indicateSkipRandomAccessToUpperLayers, .srConfig 1, .lowerTci 9 none]
#guard onLtmCellSwitch { macReset := false, ueBasedTaMeasured := false, scg := false } ltmCmd ==
  [.indicateTriggeredToUpperLayers 2 none]
#guard onLtmCellSwitch { macReset := true, ueBasedTaMeasured := true, scg := false }
    { ltmCmd with timingAdvance := 0xFFF, srConfigId := none } ==
  [.indicateTriggeredToUpperLayers 2 none, .processMeasuredTa, .rachLessOngoing, .lowerTci 9 none]
#guard onLtmCellSwitch { macReset := true, ueBasedTaMeasured := false, scg := false }
    { ltmCmd with timingAdvance := 0xFFF, srConfigId := none } ==
  [.indicateTriggeredToUpperLayers 2 none, .lowerTci 9 none]
#guard (onLtmCellSwitch { macReset := false, ueBasedTaMeasured := false, scg := false }
    (EnhancedLtmCellSwitch.cmd { targetConfigId := 1, timingAdvance := 5, tciStateId := 3, ro := 0,
                                 nccValue := 4, su := 0, repetition := 0 })).head? == some (.indicateTriggeredToUpperLayers 1 (some 4))

def candTci : CandidateCellTciStatesActivationDeactivation :=
  { candidateCellId := 2, p := 0, items := [{ du := 1, tciStateId := 5 }, { du := 0, tciStateId := 70 }] }

#guard (({} : LtmActivation).applyTci candTci |>.tci.get 2) == [128 + 5, 6]
#guard ((({} : LtmActivation).applyTci candTci |>.onTciReconfigured 2).tci.get 2) == []
#guard ((({} : LtmActivation).applyTci candTci |>.onReconfigurationWithSync false []).tci.get 2) == []
#guard ((({} : LtmActivation).applyTci candTci).applyTci { candTci with items := [] }).tci.get 2 == []
#guard (({} : LtmActivation).applySpCsi 3 { activate := 1, csiResourceConfigId1 := 7 }).spCsi.get 3 == [7]
#guard ((({} : LtmActivation).applySpCsi 3 { activate := 1, csiResourceConfigId1 := 7 }).applySpCsi 3
    { activate := 0, csiResourceConfigId1 := 7 }).spCsi.get 3 == []
#guard (((({} : LtmActivation).applySpCsi 3 { activate := 1, csiResourceConfigId1 := 7 }).applySpCsi 4
     { activate := 1, csiResourceConfigId1 := 8 }).onSyncLtm [(4, 8)] |>.spCsi.get 3) == []
#guard (((({} : LtmActivation).applySpCsi 3 { activate := 1, csiResourceConfigId1 := 7 }).applySpCsi 4
     { activate := 1, csiResourceConfigId1 := 8 }).onSyncLtm [(4, 8)] |>.spCsi.get 4) == [8]
-- IM = 1 in the second octet: the CSI-IM resource configuration ID2 is activated too.
#guard (({} : LtmActivation).applySpCsi 3
    { activate := 1, csiResourceConfigId1 := 7, items := [{ octet := 128 + 9 }] }).spCsi.get 3 == [7, 9]
-- IM = 0: the second octet carries a TCI state ID, not a resource configuration.
#guard (({} : LtmActivation).applySpCsi 3
    { activate := 1, csiResourceConfigId1 := 7, items := [{ octet := 9 }] }).spCsi.get 3 == [7]

/-! ## 5.36: conditional LTM -/

#guard cltmFulfilled [{ candidateId := 1, fulfilledForTtt := true }, { candidateId := 2, fulfilledForTtt := false },
  { candidateId := 3, l1Conditions := false, fulfilledForTtt := true }] == [1]
#guard cltmSelect [{ candidateId := 1, fulfilledForTtt := true }] 1 == some 1
#guard cltmSelect [{ candidateId := 1, fulfilledForTtt := true }] 2 == none
#guard targetConfigId 3 == 2
#guard cltmResetTtt [1, 2] (· + 10) [2] [] [(1, 40), (2, 80), (3, 5)] == [(1, 40), (2, 0), (3, 5)]
#guard cltmResetTtt [1, 2] (· + 10) [3] [11] [(1, 40), (2, 80), (3, 5)] == [(1, 0), (2, 80), (3, 5)]

def cc : CltmCtx :=
  { trigger := .l1, cgConfigured := true, twoTags := false, timerRunning := true,
    ueBasedTaMeasured := false, measuredTaValid := false, ssbAvailable := false }

#guard cltmDecide { cc with l1Rs := 4 } == .rachLess .stored (some 4)
#guard cltmDecide { cc with twoTags := true } == .rachLess .stored (some 0)
#guard cltmDecide { cc with timerRunning := false } == .rachBased true
#guard cltmDecide { cc with timerRunning := false, ueBasedTaMeasured := true, measuredTaValid := true } == .rachLess .measured (some 0)
#guard cltmDecide { cc with cgConfigured := false } == .rachBased true
#guard cltmDecide { cc with trigger := .l3 } == .rachBased true
#guard cltmDecide { cc with trigger := .l3, ssbAvailable := true } == .rachLess .stored none
#guard cltmDecide { cc with trigger := .l3, ssbAvailable := true, timerRunning := false } == .rachBased false
#guard cltmDecide { cc with trigger := .l3, timerRunning := false, ueBasedTaMeasured := true, measuredTaValid := false } == .rachBased false
#guard cltmDecide { cc with trigger := .l3, timerRunning := false, ueBasedTaMeasured := true, measuredTaValid := true } == .rachLess .measured none
#guard cltmCgActions (.rachLess .stored none) true == [.transmitInCgOccasion, .monitorPdcch "5.7"]
#guard cltmCgActions (.rachLess .stored none) false == []

/-! ## 5.18.10, 5.18.19 to 5.18.30, 5.18.40: queries -/

#guard ((({} : QueryState).trigger .case6TimingRequest 1).trigger .case6TimingRequest 1 |>.pending) ==
  [(.case6TimingRequest, 1)]
#guard (((({} : QueryState).trigger .desiredGuardSymbols 0).trigger .desiredIabMtPsdRange 0).onUlResources 1 |>.2) ==
  [(.desiredGuardSymbols, 0)]
#guard (((({} : QueryState).trigger .desiredGuardSymbols 0).trigger .desiredIabMtPsdRange 0).onUlResources 1 |>.1.pending) ==
  [(.desiredIabMtPsdRange, 0)]
#guard ((({} : QueryState).trigger .desiredGuardSymbols 0).onUlResources 0).1.pending == [(.desiredGuardSymbols, 0)]
#guard QueryKind.iabMtRecommendedBeam.ceKind == .iabMtRecommendedBeamIndication

def rbrCfg : RbrConfig := { prohibit := fun _ _ => some 50 }
def rbrM := (rbrMachine rbrCfg).toMachine .canonical
def rbrRun (is : List (TInput RbrInput)) := rbrM.run rbrM.init is
def rq : RbrQuery := { lcid := 4, uplink := true, rate := 30 }

#guard (rbrRun [.input (.request rq), .input (.ulNewTx 1)]).2 == [.instructMultiplexingAssembly rq]
#guard (rbrRun [.input (.request rq), .input (.ulNewTx 0)]).2 == []
-- the prohibit timer blocks the next query until it expires
#guard (rbrRun [.input (.request rq), .input (.ulNewTx 1), .input (.request rq), .input (.ulNewTx 1)]).2 == [.instructMultiplexingAssembly rq]
#guard (rbrRun ([.input (.request rq), .input (.ulNewTx 1), .input (.request rq)] ++ TimedMachine.ticks 50 ++
    [.input (.ulNewTx 1)])).2 == [.instructMultiplexingAssembly rq, .instructMultiplexingAssembly rq]
-- a second request while one is pending changes nothing
#guard (rbrRun [.input (.request rq), .input (.request rq)]).1.st.pending == [rq]
-- no prohibit timer configured: never sent (AMB-9907)
#guard (((rbrMachine {}).toMachine .canonical).run ((rbrMachine {}).toMachine .canonical).init
   [.input (.request rq), .input (.ulNewTx 1)] |>.2) == []
#guard (rbrRun [.input (.received rq)]).2 == [.indicateToUpperLayers rq]
#guard rbrTimer 4 true == 9

def ulrcM := (ulrcMachine { prohibit := fun _ => 20 }).toMachine .canonical
def ulrcRun (is : List (TInput UlrcInput)) := ulrcM.run ulrcM.init is

#guard (ulrcRun [.input (.request { flow := 1, rate := 500 }), .input (.request { flow := 2, rate := 800 }),
    .input (.ulSchResources [1])]).2 == [.instructMultiplexingAssembly [{ flow := 1, rate := 500 }]]
#guard (ulrcRun [.input (.request { flow := 1, rate := 500 }), .input (.request { flow := 2, rate := 800 }),
    .input (.ulSchResources [1])]).1.st.pending == [{ flow := 2, rate := 800 }]
#guard (ulrcRun [.input (.request { flow := 1, rate := 500 }), .input (.ulSchResources [])]).2 == []
#guard (ulrcRun [.input (.request { flow := 1, rate := 500 }), .input (.ulSchResources [1]),
    .input (.request { flow := 1, rate := 600 }), .input (.ulSchResources [1])]).2 ==
  [.instructMultiplexingAssembly [{ flow := 1, rate := 500 }]]
#guard (ulrcRun [.input (.received [{ flow := 0, rate := 9 }])]).2 == [.indicateRates [{ flow := 0, rate := 9 }]]

/-! ## 5.19: data inactivity -/

def diM (v : Option Nat) := (diMachine { dataInactivityTimer := v }).toMachine .canonical
def diRun (v : Option Nat) (is : List (TInput DiInput)) := (diM v).run (diM v).init is

#guard (diRun (some 10) ([.input (.received .dtch)] ++ TimedMachine.ticks 10)).2 == [.indicateExpiryToUpperLayers]
#guard (diRun (some 10) ([.input (.received .dtch)] ++ TimedMachine.ticks 9)).2 == []
#guard (diRun (some 10) ([.input (.received .dtch)] ++ TimedMachine.ticks 9 ++ [.input (.transmitted .dcch)] ++
    TimedMachine.ticks 9)).2 == []
#guard (diRun (some 10) ([.input (.transmitted .ccch)] ++ TimedMachine.ticks 20)).2 == []
#guard (diRun (some 10) ([.input (.received .ccch)] ++ TimedMachine.ticks 10)).2 == [.indicateExpiryToUpperLayers]
#guard (diRun none ([.input (.received .dtch)] ++ TimedMachine.ticks 50)).2 == []

/-! ## 5.18.20, 5.18.21, 5.24, 5.25, 5.26: positioning -/

#guard (({} : PosGapState).onCommand { activate := 1, positioningMgId := 3 }) ==
  ({ activated := [3] }, [.activateAndFollow514 3])
#guard ((({} : PosGapState).onCommand { activate := 1, positioningMgId := 3 }).1.onCommand
    { activate := 0, positioningMgId := 3 }) == ({ activated := [] }, [.deactivate 3])
#guard (({} : PpwState).onCommand
    { numEntry := 1, items := [{ servingCellId := 0, ppwId := 2, activate := 1 }, { servingCellId := 1, ppwId := 0, activate := 1 }] }) ==
  ({ activated := [(0, 2), (1, 0)] }, [.activateAndFollow524 0 2, .activateAndFollow524 1 0])
#guard ((({} : PpwState).onCommand { numEntry := 0, items := [{ servingCellId := 0, ppwId := 2, activate := 1 }] }).1.onBwpActivation 0 [2]).activated == []
#guard ppwRxIn true true true false false == some .monitorPdcchForRa
#guard ppwRxIn true true false true false == some .monitorPdcchForRa
#guard ppwRxIn true true false false true == some .monitorPdcchForRa
#guard ppwRxIn true true false false false == some .receiveNothing
#guard ppwRxIn true false false false false == none
#guard ppwRxIn false true false false false == none
#guard (({} : PosGapRequest).onUpperRequest true 3).evaluate false [] true == ({}, [.generateCe true 3])
#guard (({} : PosGapRequest).onUpperRequest true 3).evaluate false [] false ==
  ({ triggered := some (true, 3) }, [.triggerSr])
#guard (({} : PosGapRequest).onUpperRequest true 3).evaluate false [3] true == ({}, [])
#guard (({} : PosGapRequest).onUpperRequest false 3).evaluate false [] true == ({}, [])
#guard (({} : PosGapRequest).onUpperRequest true 3).evaluate true [] true == ({}, [])
#guard ((({} : PosGapRequest).onUpperRequest true 3 |>.onUpperRequest false 4).triggered) == some (false, 4)

def psc : PosSrsConfig := { rsrpChangeThreshold := some 6 }
#guard posSrsTaValid psc { storedRsrp := some (-90) } (-85) true false
#guard !posSrsTaValid psc { storedRsrp := some (-90) } (-80) true false
#guard !posSrsTaValid psc { storedRsrp := some (-90) } (-90) false false
#guard !posSrsTaValid psc {} (-90) true false
#guard posSrsTaValid { psc with validityAreaConfigured := true, validityAreaRsrp := some 3 } { storedRsrp := some (-90) } (-88) false true
#guard !posSrsTaValid { psc with validityAreaConfigured := true, validityAreaRsrp := some 3 } { storedRsrp := some (-90) } (-85) false true
#guard (PosSrsState.onEvent psc {} .configurationReceived (-77)).storedRsrp == some (-77)
#guard (PosSrsState.onEvent psc { storedRsrp := some 1 } .upperLayerUpdate (-77)).storedRsrp == some 1
#guard (PosSrsState.onEvent { psc with validityAreaConfigured := true } { storedRsrp := some 1 } .upperLayerUpdate (-77)).storedRsrp == some (-77)
#guard posSrsTxAllowed true true && !posSrsTxAllowed false true

/-! ## 5.21: LBT -/

def lbtCfg : LbtConfig := { maxCount := 3, detectionTimer := 20, spCell := true, prachBwps := [1, 2] }
def lbtM (c : LbtConfig) := (lbtMachine c).toMachine .canonical
def lbtRun (c : LbtConfig) (is : List (TInput LbtInput)) := (lbtM c).run (lbtM c).init is
def lf : TInput LbtInput := .input .lbtFailure

#guard (lbtRun lbtCfg [lf, lf]).2 == []
#guard (lbtRun lbtCfg [lf, lf, lf]).2 ==
  [.triggered 0, .stopRandomAccess, .switchUlBwp 1, .initiateRandomAccess]
#guard (lbtRun lbtCfg [lf, lf, lf]).1.st.activeBwp == 1
-- the timer clears the counter
#guard (lbtRun lbtCfg ([lf, lf] ++ TimedMachine.ticks 20 ++ [lf])).2 == []
#guard (lbtRun lbtCfg ([lf, lf] ++ TimedMachine.ticks 20 ++ [lf])).1.st.counter == 1
-- all PRACH BWPs failed: indicate to upper layers
#guard (lbtRun { lbtCfg with prachBwps := [0] } [lf, lf, lf]).2 == [.triggered 0, .indicateUpper]
#guard (lbtRun { lbtCfg with spCell := false } [lf, lf, lf]).2 == [.triggered 0]
-- cancel on RA success
#guard (lbtRun lbtCfg [lf, lf, lf, .input .raSuccess]).1.st.triggered == []
#guard (lbtRun lbtCfg [lf, lf, lf, .input .raSuccess]).1.st.counter == 0
-- SCell: cancelled by the CE only without LBT failure indication
#guard (lbtRun { lbtCfg with spCell := false } [lf, lf, lf, .input (.lbtCeTransmitted true true)]).1.st.triggered == [0]
#guard (lbtRun { lbtCfg with spCell := false } [lf, lf, lf, .input (.lbtCeTransmitted false true)]).1.st.triggered == []
#guard (lbtRun lbtCfg [lf, lf, lf, .input .recoveryConfigReconfigured]).1.st.triggered == []
#guard (lbtRun lbtCfg [lf, lf, lf, .input .recoveryConfigReconfigured]).1.st.counter == 0
-- LBT_COUNTER is reset only when triggered failures are cancelled: with none triggered, a
-- successful Random Access or a reconfiguration of the recovery keeps the counter.
#guard (lbtRun lbtCfg [lf, lf, .input .raSuccess]).1.st.counter == 2
#guard (lbtRun lbtCfg [lf, lf, .input .recoveryConfigReconfigured]).1.st.counter == 2
#guard (lbtRun { lbtCfg with spCell := false } [lf, lf, .input (.lbtCeTransmitted false true)]).1.st.counter == 2
#guard (lbtRun { lbtCfg with spCell := false } [lf, lf, lf, .input (.lbtCeTransmitted false true)]).1.st.counter == 0
#guard (lbtRun lbtCfg [lf, lf, .input .timerOrCountReconfigured, lf, lf]).2 == []
private def lbtSpFailed (fits : Bool) : LbtCell :=
  { state := some { triggered := [0] }, spCell := true, fits := fits }
private def lbtSCellFailed : LbtCell := { state := some { triggered := [0] } }
private def lbtHealthy (fits : Bool) : LbtCell := { fits := fits }

#guard lbtCeDecision [lbtSpFailed true] == some .generateCe
#guard lbtCeDecision [lbtSpFailed false] == none
#guard lbtCeDecision [lbtSCellFailed, lbtHealthy true] == some .generateCe
#guard lbtCeDecision [lbtSCellFailed, lbtHealthy false] == some .triggerSr
#guard lbtCeDecision [lbtSpFailed false, lbtSCellFailed] == some .triggerSr
#guard lbtCeDecision [lbtHealthy true] == none

/-! ## 5.27: SDT -/

def sdtCfg : SdtConfig :=
  { dataVolumeThreshold := 1000, sdtRsrpThreshold := some (-100), mtSdtRsrpThreshold := some (-110),
    cgMtSdtMaxDuration := some 40, hasSul := true, rsrpThresholdSsbSul := -120 }
def sdtF : SdtFacts :=
  { kind := .mo, lcs := [{ maxDurationToNextCg := some 30 }, { maxDurationToNextCg := some 20 }, {}],
    dataVolume := 500, rsrp := -90, cgOnNul := true, taValid := true, ssbAvailable := true,
    gapToCgOccasion := 10, raSdtSelectable := true }

#guard sdtMaxDurationMo sdtF.lcs == some 20
#guard sdtMaxDurationMo [{}] == none
#guard sdtMaxDuration sdtCfg .mt [] == some 40
#guard sdtRsrpThreshold sdtCfg .mo == some (-100)
#guard sdtRsrpThreshold sdtCfg .mt == some (-110)
#guard sdtRsrpThreshold { sdtCfg with mtSdtRsrpThreshold := none } .mt == some (-100)
#guard sdtDecide sdtCfg sdtF == .cgSdt .nul
#guard sdtDecide sdtCfg { sdtF with dataVolume := 1001 } == .notFulfilled
#guard sdtDecide sdtCfg { sdtF with rsrp := -100 } == .notFulfilled
#guard sdtDecide sdtCfg { sdtF with taValid := false } == .randomAccess false
#guard sdtDecide sdtCfg { sdtF with taValid := false, raSdtSelectable := false } == .notFulfilled
#guard sdtDecide sdtCfg { sdtF with gapToCgOccasion := 20 } == .randomAccess false
#guard sdtDecide sdtCfg { sdtF with lcs := [{ cgType1Allowed := some false }] } == .randomAccess false
#guard sdtDecide sdtCfg { sdtF with kind := .mt, lcs := [{ cgType1Allowed := some false }], gapToCgOccasion := 39 } ==
  .cgSdt .nul
#guard sdtDecide sdtCfg { sdtF with kind := .mt, taValid := false, cgSdtTatRunning := true, raSdtSelectable := false } ==
  .randomAccess true
#guard sdtDecide sdtCfg { sdtF with kind := .mt, dataVolume := 10000 } == .cgSdt .nul
-- supplementary uplink
#guard sdtDecide sdtCfg { sdtF with rsrp := -125, cgOnSul := true, cgOnNul := false, kind := .mt } ==
  .notFulfilled
#guard sdtDecide { sdtCfg with mtSdtRsrpThreshold := none, sdtRsrpThreshold := none }
    { sdtF with rsrp := -125, cgOnSul := true, cgOnNul := false, kind := .mt } == .cgSdt .sul
#guard sdtBfrActions true false true (-110) (-100) == [.startProhibitTimer, .initiateRandomAccess]
#guard sdtBfrActions true true true (-110) (-100) == []
#guard sdtBfrActions false false true (-110) (-100) == []
#guard sdtBfrActions true false false (-110) (-100) == []
#guard sdtBfrActions true false true (-90) (-100) == []
#guard onCgSdtConfigured (-90) == [.storeRsrp (-90)]
#guard cgSdtTaValid (some (-90)) (-87) true (some 3) true
#guard !cgSdtTaValid (some (-90)) (-86) true (some 3) true
#guard cgSdtTaValid (some (-90)) (-50) true none true
#guard !cgSdtTaValid (some (-90)) (-87) false (some 3) true
#guard !cgSdtTaValid (some (-90)) (-87) true (some 3) false
#guard !cgSdtTaValid none (-87) true none true

/-! ## 5.29: SCG activation -/

#guard (scgStep {} (.activated true true)).2 ==
  [.indicateRaNeeded, .activateScg, .reinitCgType1, .normalOp .srs, .normalOp .csiReport,
   .normalOp .pdcchMonitoring, .normalOp .pucch, .normalOp .rach, .initBj]
#guard (scgStep {} (.activated false false)).2.head? == some .indicateRaNeeded
#guard (scgStep {} (.activated false true)).2.head? == some .activateScg
#guard (scgStep {} .deactivated).2 ==
  [.deactivateScells, .deactivateScg, .clearDlAssignmentAndUlType2, .suspendCgType1, .resetMac, .flushHarq]
#guard !(scgMachine.run scgMachine.init [.deactivated]).1.active
#guard (scgMachine.run scgMachine.init [.deactivated, .activated false true]).1.active
#guard !scgPermitted { active := false } .pucch
#guard scgPermitted { active := true } .rach

/-! ## 5.30: FR2 UL gap -/

#guard fr2GapRestricts true false false
#guard fr2GapRestricts false true false
#guard !fr2GapRestricts false true true
#guard !fr2GapRestricts false false false
#guard fr2GapPermits true true false false .prach
#guard fr2GapPermits true true false false .msg3OrMsgAPayload
#guard fr2GapPermits true true false false .ulSchConfiguredGrant
#guard fr2GapPermits true true false false .modeBUeInitiatedCsiReport
#guard fr2GapPermits true true false false .pucchSrUeInitiatedLrr
#guard !fr2GapPermits true true false false .ulSchDynamic
#guard !fr2GapPermits true true false false .other
#guard fr2GapPermits true true false false (.csiReportDuringActivation 3 10)
#guard !fr2GapPermits true true false false (.csiReportDuringActivation 3 9)
#guard !fr2GapPermits true true false false (.csiReportDuringActivation 0 50)
#guard fr2GapPermits true true false false (.l1RsrpReportDuringActivation false 12)
#guard !fr2GapPermits true true false false (.l1RsrpReportDuringActivation true 12)
#guard fr2GapPermits false true false false .ulSchDynamic
#guard fr2GapPermits true false false false .ulSchDynamic
#guard !fr2GapPermits true false true false .ulSchDynamic
#guard fr2GapPermits true false true true .ulSchDynamic

/-! ## 5.33: RACH-less handover -/

#guard rachlessHo { cgRrcConfigured := true } ==
  [.selectConfiguredGrant, .firstPuschInCgOccasion, .monitorPdcchCg]
#guard rachlessHo { cgRrcConfigured := false, tciStateId := some 3, ssbIndex := some 5 } ==
  [.indicateTciState 3, .monitorPdcch]
#guard rachlessHo { cgRrcConfigured := false, ssbIndex := some 5 } == [.indicateSsbIndex 5, .monitorPdcch]
#guard rachlessHo { cgRrcConfigured := false } == [.monitorPdcch]

/-! ## 5.34: cell DTX and cell DRX -/

def cdp : CellDtxDrxParams := { onDuration := 5, startOffset := 3, slotOffset := 2, cycle := 20 }
def cdM := (cellDtxDrxMachine cdp).toMachine .canonical
def cdRun (is : List (TInput CellDtxDrxInput)) := cdM.run cdM.init is

#guard (cdRun [.input (.configured .dtx true), .input (.subframe 3)]).2 == [.startOnDuration 2]
#guard (cdRun [.input (.configured .dtx true), .input (.subframe 23)]).2 == [.startOnDuration 2]
#guard (cdRun [.input (.configured .dtx true), .input (.subframe 4)]).2 == []
#guard (cdRun [.input (.configured .dtx false), .input (.subframe 3)]).2 == []
#guard (cdRun [.input (.subframe 3)]).2 == []
#guard (cdRun [.input (.configured .dtx false), .input (.lowerDtx true), .input (.subframe 3)]).2 == [.startOnDuration 2]
#guard (cdRun [.input (.configured .drx true), .input (.lowerDtx true)]).1.st.dtxActive == false
#guard (cdRun [.input (.configured .dtxdrx true)]).1.st == { ty := some .dtxdrx, dtxActive := true, drxActive := true }
#guard (cdRun [.input (.configured .dtxdrx true), .input (.configured .drx true)]).1.st.dtxActive == false
#guard (cdRun [.input (.configured .dtxdrx true), .input .released]).1.st == {}
-- a slot offset of at least one tick delays the start of the on-duration timer
def cdpD : CellDtxDrxParams := { cdp with slotOffsetTicks := 2 }
def cdMD := (cellDtxDrxMachine cdpD).toMachine .canonical
#guard (cdMD.run cdMD.init [.input (.configured .dtx true), .input (.subframe 3)]).2 == []
#guard !(cdMD.run cdMD.init [.input (.configured .dtx true), .input (.subframe 3)]).1.timers.isRunning .onDurationTimer
#guard (cdMD.run cdMD.init [.input (.configured .dtx true), .input (.subframe 3)]).1.timers.isRunning .slotOffsetTimer
#guard !(cdMD.run cdMD.init ([.input (.configured .dtx true), .input (.subframe 3)] ++ TimedMachine.ticks 1)).1.timers.isRunning .onDurationTimer
#guard (cdMD.run cdMD.init ([.input (.configured .dtx true), .input (.subframe 3)] ++ TimedMachine.ticks 2)).1.timers.isRunning .onDurationTimer
#guard (cdMD.run cdMD.init ([.input (.configured .dtx true), .input (.subframe 3)] ++ TimedMachine.ticks 2)).2 == [.startOnDuration 2]
-- released before the offset elapsed: nothing starts
#guard (cdMD.run cdMD.init ([.input (.configured .dtx true), .input (.subframe 3), .input .released] ++ TimedMachine.ticks 3)).2 == []
-- the on-duration timer defines the Active Period
#guard (cdM.run cdM.init [.input (.configured .dtx true), .input (.subframe 3)]).1.timers.isRunning .onDurationTimer
#guard !(cdM.run cdM.init ([.input (.configured .dtx true), .input (.subframe 3)] ++ TimedMachine.ticks 5)).1.timers.isRunning .onDurationTimer
#guard dtxMustMonitor { dtxActivated := false, inActivePeriod := false, groupMonitoring := false, raResponseWindowOnSpCell := false }
#guard dtxMustMonitor { dtxActivated := true, inActivePeriod := true, groupMonitoring := false, raResponseWindowOnSpCell := false }
#guard !dtxMustMonitor { dtxActivated := true, inActivePeriod := false, groupMonitoring := false, raResponseWindowOnSpCell := false }
#guard dtxMustMonitor { dtxActivated := true, inActivePeriod := false, groupMonitoring := true, raResponseWindowOnSpCell := false }
#guard dtxMustMonitor { dtxActivated := true, inActivePeriod := false, groupMonitoring := false, raResponseWindowOnSpCell := true }
#guard dtxMayDropPdcch { dtxActivated := true, inActivePeriod := false, groupMonitoring := false, raResponseWindowOnSpCell := false }
#guard dtxMayDropSps true false && !dtxMayDropSps true true && !dtxMayDropSps false false
#guard cellDrxRestrictions false false true true == []
#guard cellDrxRestrictions true true true true == []
#guard (cellDrxRestrictions true false false false).length == 7
#guard (cellDrxRestrictions true false true true).length == 9
#guard (cellDrxRestrictions true false true false).contains .noPeriodicSrs
#guard !(cellDrxRestrictions true false false true).contains .noPeriodicSrs
#guard cellDrxInitiatesRa true false true true false
#guard cellDrxInitiatesRa true false true false true
#guard !cellDrxInitiatesRa true false false true false
#guard !cellDrxInitiatesRa true true true true false

/-! ## 5.35: L1 measurement and event triggered report -/

def smp (v : Int) : L1Sample := ⟨v + 7, v⟩ -- the raw sample differs from the filtered result

def ep : LtmEventParams := { hys := 2, thresh1 := -100, thresh2 := -90, off := 3, obn := 1, obs := 0 }

#guard ltm2Enter ep (smp (-105))
#guard !ltm2Enter ep (smp (-102))
#guard ltm2Leave ep (smp (-97))
#guard !ltm2Leave ep (smp (-98))
#guard ltm3Enter ep (smp (-80)) (smp (-90))
#guard !ltm3Enter ep (smp (-87)) (smp (-90))
#guard ltm3Leave ep (smp (-95)) (smp (-90))
#guard ltm4Enter { ep with thresh1 := -95 } (smp (-90))
#guard !ltm4Enter { ep with thresh1 := -95 } (smp (-94))
#guard ltm4Leave { ep with thresh1 := -95 } (smp (-100))
#guard ltm5Enter ep (smp (-90)) (smp (-80)) -- Ms + Hys < -100 fails
  == false
#guard ltm5Enter ep (smp (-80)) (smp (-110)) -- Ms = -110: -108 < -100 and Mn + 1 - 2 = -81 > -90
#guard ltm5Leave ep (smp (-80)) (smp (-90))
#guard !ltm5Leave ep (smp (-80)) (smp (-102))
#guard currentBeam [4] 9 == some 4
#guard currentBeam [4, 6] 6 == some 6
#guard currentBeam [4, 6] 7 == none
#guard currentBeam [] 0 == none
-- Evaluation uses the layer 1 filtered result, not the raw sample (here 7 dB better than filtered).
#guard ltm2Enter ep ⟨-95, -105⟩
#guard !ltm2Enter ep ⟨-105, -95⟩
#guard (l1EvaluateLtm2 {} ep {} [(5, ⟨-95, -105⟩), (6, ⟨-105, -95⟩)]).entering == [5]

def app : L1Applicability :=
  { eventLtm2 := true, eventLtm3 := true, nzpCsiRs := true, tciRs := 12, qclSsb := 3,
    resourceConfigs := [(0, [(1, [10, 11]), (2, [20]), (3, [30])]), (1, [(9, [90])])] }

#guard app.applicable == ([12], [(1, 10), (1, 11), (2, 20), (3, 30)])
#guard { app with nzpCsiRs := false }.applicable.1 == [3]
#guard { app with candidateList := some [2] }.applicable.2 == [(2, 20)]
-- the SpCell is not a candidate of its own, listed or not
#guard { app with spCellCandidate := some 1 }.applicable.2 == [(2, 20), (3, 30)]
#guard { app with spCellCandidate := some 2, candidateList := some [2, 3] }.applicable.2 == [(3, 30)]
#guard { app with eventLtm3 := false }.applicable.2 == []
#guard { app with eventLtm2 := false }.applicable.1 == []
#guard { app with resourcesForChannelMeasurement := 1 }.applicable.2 == [(9, 90)]
#guard { app with resourcesForChannelMeasurement := 5 }.applicable.2 == []
#guard app.measuresCurrentBeam == some 12
#guard { app with eventLtm3 := false, eventLtm4 := true }.measuresCurrentBeam == none
#guard { app with eventLtm3 := false, eventLtm4 := true, reportCurrentBeam := true }.measuresCurrentBeam == some 12

def l1c : L1ReportConfig := { reportOnLeave := true, reportAmount := some 3, reportInterval := 40 }
def l1M (c : L1ReportConfig) := (l1Machine c).toMachine .canonical
def l1Run (c : L1ReportConfig) (is : List (TInput L1Input)) := (l1M c).run (l1M c).init is

-- entry of two beams triggers; the full report moves them to the reported list
#guard (l1Run l1c [.input (.evaluate [5, 6] [])]).1.st.entering == [5, 6]
#guard (l1Run l1c [.input (.evaluate [5, 6] [])]).1.st.pending == [.entry]
#guard (l1Run l1c [.input (.evaluate [5, 6] []), .input (.ulResources true true true)]).2 == [.generateReport]
#guard (l1Run l1c [.input (.evaluate [5, 6] []), .input (.ulResources true true true)]).1.st ==
  { mrEntry := true, reported := [5, 6], mrSent := 1 }
-- a new beam triggers: a reported beam that still meets the condition is entering again
#guard (l1Run l1c [.input (.evaluate [5] []), .input (.ulResources true true true),
    .input (.evaluate [5, 6] [])]).1.st.entering == [5, 6]
#guard truncatedBeams { entering := [5, 6], reported := [5] } [5, 6, 7] 8 == [5, 6, 7]
-- the periodical timer runs until reportAmount reports were sent
#guard (l1Run l1c [.input (.evaluate [5] []), .input (.ulResources true true true)]).1.timers.isRunning .periodicReportingTimer
#guard (l1Run l1c ([.input (.evaluate [5] []), .input (.ulResources true true true)] ++ TimedMachine.ticks 40)).1.st.pending
  == [.periodic]
#guard (l1Run l1c ([.input (.evaluate [5] []), .input (.ulResources true true true)] ++ TimedMachine.ticks 40 ++
    [.input (.ulResources true true true)] ++ TimedMachine.ticks 40 ++ [.input (.ulResources true true true)])).1.st.mrSent == 3
#guard !(l1Run l1c ([.input (.evaluate [5] []), .input (.ulResources true true true)] ++ TimedMachine.ticks 40 ++
    [.input (.ulResources true true true)] ++ TimedMachine.ticks 40 ++ [.input (.ulResources true true true)])).1.timers.isRunning
      .periodicReportingTimer
-- a beam already reported does not trigger again; leaving moves it to the leaving list
#guard (l1Run l1c [.input (.evaluate [5] []), .input (.ulResources true true true), .input (.evaluate [5] [])]).1.st.pending == []
#guard (l1Run l1c [.input (.evaluate [5] []), .input (.ulResources true true true), .input (.evaluate [] [5])]).1.st ==
  { mrEntry := true, leaving := [5], mrSent := 1, pending := [.leave] }
#guard (l1Run { l1c with reportOnLeave := false }
    [.input (.evaluate [5] []), .input (.ulResources true true true), .input (.evaluate [] [5])]).1.st.pending == []
-- re-entry of a leaving beam puts it back in the reported list
#guard (l1Run l1c [.input (.evaluate [5] []), .input (.ulResources true true true), .input (.evaluate [] [5]),
    .input (.evaluate [5] [])]).1.st.reported == [5]
-- leaving of an entering beam removes it
#guard (l1Run l1c [.input (.evaluate [5] []), .input (.evaluate [] [5])]).1.st.entering == []
-- no room: truncated or SR
#guard (l1Run l1c [.input (.evaluate [5] []), .input (.ulResources true false true)]).2 == [.generateTruncatedReport]
#guard (l1Run l1c [.input (.evaluate [5] []), .input (.ulResources false false false)]).2 == [.triggerSr]
-- nothing triggered: nothing to send
#guard (l1Run l1c [.input (.ulResources true true true)]).2 == []
-- reconfiguration clears everything
#guard (l1Run l1c [.input (.evaluate [5] []), .input .removedOrModified]).1.st == {}
#guard (l1Run l1c [.input (.evaluate [5] []), .input .removedOrModified]).2 == [.resetTtt]
-- the counter restarts at 0 when an entry condition triggered the new report
#guard (l1Run { l1c with reportAmount := some 2 }
    [.input (.evaluate [5] []), .input (.ulResources true true true), .input (.evaluate [6] []),
     .input (.ulResources true true true)]).1.st.mrSent == 1
#guard truncatedBeams { entering := [1], leaving := [2], reported := [3] } [4, 1, 2, 3, 5] 3 == [1, 2, 3]
#guard truncatedBeams { entering := [1], leaving := [2], reported := [3] } [4, 1, 2, 3, 5] 5 == [1, 2, 3, 4, 5]
#guard truncatedBeams { entering := [1], leaving := [2], reported := [3] } [4] 2 == [1, 2]
#guard l1TruncatedReport { entering := [1], pending := [.entry] } true false true [4, 1] 2
  == some [1, 4]
#guard l1TruncatedReport { entering := [1], pending := [.entry] } true true true [4, 1] 2 == none

/-! ## MBS DRX: a multicast PDCCH transmission outside Active Time -/

def mbsCfgDrx : MbsDrxConfig := { mode := .multicastConfigured, rttPtmTicks := some 4 }
def mbsOnDuration : TCtx MbsTimer :=
  { timers := { remaining := fun t => if t == .onDurationPtm then some 3 else none }, now := 0 }
def mbsIdle : TCtx MbsTimer := { timers := { remaining := fun _ => none }, now := 0 }
def mbsDl (src : McSrc) : TEvent MbsInput MbsTimer := .input (.mcDl 0 src {})

#guard (mbsHandle mbsCfgDrx mbsIdle {} (mbsDl .pdcchGRnti)).2.1 == []
#guard (mbsHandle mbsCfgDrx mbsOnDuration {} (mbsDl .pdcchGRnti)).2.1 != []
#guard (mbsHandle mbsCfgDrx mbsIdle {} (mbsDl .configured)).2.1 != []

end FiveGLean.TS38321.Tests
