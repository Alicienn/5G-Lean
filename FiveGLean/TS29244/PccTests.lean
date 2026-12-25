/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29244.Pcc

/-!
# Tests for TS 29.244 clause 5.4 PFCP Policy and Charging Control (`Pcc`)

Executable `#guard` and `example ... := by decide` checks exercising gating,
QoS/bitrate enforcement, DL DSCP and SCI marking, usage monitoring, redirection,
traffic steering, predefined PCC/ADC rules, URR measurement/thresholds/quotas,
tariff change splitting, application detection reporting, transport level marking,
deferred PDR activation/deactivation, packet rate enforcement, and SNPN/RG QoS
differentiation.
-/

namespace FiveGLean.TS29244.PccTests

open FiveGLean.TS29244.Pcc

/-! ## Flow direction and gating (clauses 5.4.3, 5.4.4) -/

#guard flowDirection (some .access) none == some .ul
#guard flowDirection (some .core) none == some .dl
#guard flowDirection (some .sgiLanN6Lan) none == some .dl
#guard flowDirection none (some .core) == some .ul
#guard flowDirection none (some .access) == some .dl

private def samplePkt : PccPacket :=
  { srcIf := .access, sizeBytes := 200, tunneled := true, isHttp := true,
    flowInfo := some "permit out ip", appInstanceId := some "inst-1",
    ueIp := some "10.0.0.1", networkInstance := some "internet" }

#guard applyGating [{ ul := .open, dl := .open }] .ul samplePkt == .forward samplePkt
#guard applyGating [{ ul := .open, dl := .open }, { ul := .closed, dl := .open }] .ul samplePkt
  == .discard
#guard applyGating [{ ul := .open, dl := .closed }] .ul samplePkt == .forward samplePkt

example : (applyGating [{ ul := .closed, dl := .open }] .ul samplePkt).isForward = false := by
  decide

/-! ## Bitrate enforcement and QoS provisioning (clause 5.4.4) -/

private def sampleQer : Qer :=
  { qerId := 10
    ulRate := { mbr := some 500 }
    dlRate := { mbr := some 1000 }
    dlFlowMarking := some { dscp := some 46, sci := some 3 } }

#guard enforceQerBitrate sampleQer .ul 300 samplePkt == .forward samplePkt
#guard enforceQerBitrate sampleQer .ul 350 samplePkt == .discard
#guard enforceQosList [sampleQer] .ul 200 samplePkt == .forward samplePkt

private def sampleRules : List PccRuleSpec :=
  [{ targetId := "sdf-voice", precedence := 10, gbrQfi := some 1,
     ulRate := { gbr := some 64, mbr := some 128 } }]

private def qosRes : QosProvisionResult :=
  provisionQosControl [] sampleRules 1 { mbr := some 1000 } { mbr := some 2000 } 100 200

#guard qosRes.pdrs.length == 2
#guard qosRes.pdrs.all (fun p => p.precedence == 10)
#guard qosRes.pdrs.all (fun p => p.qerIds.contains 1)
#guard qosRes.qers.length == 3

private def videoRule : PccRuleSpec :=
  { targetId := "sdf-video"
    precedence := 20
    gbrQfi := some 1
    ulRate := { gbr := some 100, mbr := some 200 } }

/-- Two SDFs with the same GBR QFI share one aggregate QER. -/
private def qosShared : QosProvisionResult :=
  provisionQosControl [] (sampleRules ++ [videoRule]) 1 {} {} 100 200

#guard qosShared.qers.length == 4
#guard (qosShared.qers.filter fun q => q.scope == .aggregateGbrQfi 1).map (·.ulRate.gbr)
  == [some 164]

/-! ## DL DSCP marking (5.4.5) and SCI marking (5.4.12) -/

#guard (applyDlDscpMarking (some sampleQer) samplePkt).innerDscp == some 46
#guard (applyDlDscpMarking (some sampleQer) samplePkt).outerDscp == none
#guard applyDlDscpMarking (stopDlDscpMarking sampleQer .removeQer) samplePkt == samplePkt
#guard applyDlDscpMarking (stopDlDscpMarking sampleQer .clearDlFlowMarkingIe) samplePkt
  == samplePkt

#guard (applySciMarking (some sampleQer) samplePkt).sci == some 3
#guard applySciMarking (stopSciMarking sampleQer .clearDlFlowMarkingIe) samplePkt == samplePkt

/-! ## Usage monitoring (clause 5.4.6) -/

private def monRes :=
  provisionUsageMonitoring qosRes.pdrs 50 "mk-1" (.session ["sdf-excluded"]) (some 1000)

#guard monRes.2.monitoringKey == some "mk-1"
#guard monRes.2.triggers.volth == true
#guard monRes.1.all (fun p => p.urrIds.contains 50)

/-! ## Traffic redirection (clause 5.4.7) -/

#guard redirectEnforcementPoint .epc == .upFunction
#guard redirectEnforcementPoint .fiveGc == .upFunction
#guard upRedirectCapabilityValid true false == false
#guard upRedirectCapabilityValid false false == true

private def httpRedirCfg : RedirectConfig :=
  { source := .pcrfOrPcf
    cpDestination := some { addrType := .ipv4, address := "http://portal.example" }
    upPreconfiguredPolicyId := some "up-fallback"
    isHttp := true }

private def httpRedirFar : Far := buildRedirectFar 300 httpRedirCfg

#guard httpRedirFar.redirectInfo.map (·.address) == some "http://portal.example"
#guard (redirectConfigOf none (some { addrType := .ipv4, address := "cp" }) (some "up")).source
  == .cpPreconfigured
#guard httpRedirFar.destInterface == some .access
#guard httpRedirFar.redirectInfo.map (·.addrType) == some .url

/-! ## Traffic steering (clause 5.4.8) -/

#guard trstFeatureValid true { trst := false, afsfc := false } == false
#guard afsfcFeatureValid true { trst := true, afsfc := true } == true
#guard afsfcFeatureValid false { trst := false, afsfc := true } == false

private def steerRes :=
  provisionTrafficSteering [] "app-steer" 310 (.forwardingPolicy "chain-1") 400

#guard steerRes.2.forwardingPolicyId == some "chain-1"
#guard steerRes.1.head?.bind (·.farId) == some 310
#guard (makeFromLanPdr 401 50 "app-steer" 311).sourceIf == .sgiLanN6Lan

/-! ## Predefined PCC/ADC rules (clause 5.4.9) -/

#guard isPredefinedRuleId 0x80000001 == true
#guard isPredefinedRuleId 42 == false

private def predefBadReq : PredefinedActivationReq :=
  { msgKind := .sessionEstCreatePdr
    pdrId := 1
    referencedUrrIds := [0x80000005]
    createUpdateUrrIds := [0x80000005] }

#guard validatePredefinedActivationReq predefBadReq == false

private def predefGoodReq : PredefinedActivationReq :=
  { msgKind := .sessionModUpdatePdr
    pdrId := 1
    referencedUrrIds := [0x80000005]
    createUpdateUrrIds := [10] }

#guard validatePredefinedActivationReq predefGoodReq == true

private def predefConflictReq : PredefinedActivationReq :=
  { msgKind := .sessionModUpdatePdr
    pdrId := 1
    activateRuleNames := ["gold"]
    referencedUrrIds := [0x80000005] }

#guard handlePredefinedConflict .rejectRuleFailure { urrIds := [0x80000001] } predefConflictReq
  == .rejected (.ruleError 0x80000005) 0x80000005
#guard handlePredefinedConflict .overwriteWithExplicitId
    { farIds := [0x80000002], urrIds := [0x80000001] } predefConflictReq
  == .accepted { farIds := [0x80000002], urrIds := [0x80000005] }
#guard handlePredefinedConflict .rejectRuleFailure {}
    { predefConflictReq with activateRuleNames := [] }
  == .accepted { urrIds := [0x80000005] }

private def pdrWithPredef : PccPdr :=
  { pdrId := 7, precedence := 50, sourceIf := .access,
    activePredefinedRules := ["rule-a", "rule-b"],
    farId := some 0x80000002, urrIds := [0x80000003], qerIds := [0x80000004] }

#guard (deactivatePredefinedRulesByName pdrWithPredef ["rule-a"]).activePredefinedRules
  == ["rule-b"]
#guard (removePredefinedRuleIds pdrWithPredef [0x80000002] [0x80000003] []).farId == none
#guard (removePredefinedRuleIds pdrWithPredef [0x80000002] [0x80000003] []).urrIds == []
#guard (removePredefinedRuleIds pdrWithPredef [0x80000002] [0x80000003] []).qerIds
  == [0x80000004]

/-! ## Charging, thresholds, quotas, tariff change, and ADI (clauses 5.4.10, 5.4.11) -/

private def onlineUrr : UrrConfig :=
  withTariffMonitoringTimes
    (provisionOnlineQuotaUrr 70 (.chargingKeyService 100 200)
      (some 1000) none (some 500) none true true)
    50 [100]

private def step1 := measureTraffic onlineUrr {} { now := 10, volume := 600, duration := 10 }
#guard step1.state.measuredVolume == 600
#guard step1.state.volThresholdReported == true
#guard step1.reports.any (fun r => r.trigger == .volth)
#guard step1.state.measurementStopped == false

private def step2 :=
  measureTraffic onlineUrr step1.state
    { now := 20, volume := 500, duration := 5, packet := some samplePkt }
#guard step2.state.quotaExhausted == true
#guard step2.state.measurementStopped == true
#guard step2.triggerFinalQuotaRedirect == true
#guard step2.state.storedHttpPacket == some samplePkt
#guard step2.reports.any (fun r => r.trigger == .finalQuotaExhausted)

private def step3 := measureTraffic onlineUrr step2.state { now := 30, volume := 999 }
#guard step3.state.measuredVolume == 1100
#guard step3.reports == []

private def appUrr : UrrConfig := createAppReportingUrr 80 true true none true true
private def appStart :=
  measureTraffic appUrr {} { now := 1, appId := some "video", packet := some samplePkt }
#guard appStart.reports.any (fun r =>
  r.trigger == .startOfTraffic && r.appDetectionInfo == some { appId := "video" })

private def appStop :=
  measureTraffic appUrr appStart.state
    { now := 2, appId := some "video", isAppStop := true, packet := some samplePkt }
#guard appStop.reports.any (fun r =>
  r.trigger == .stopOfTraffic && r.appDetectionInfo == some { appId := "video" })

private def instanceUrr : UrrConfig := { appUrr with reducedAppDetInfo := false }
private def instancePkt (i : String) : PccPacket :=
  { samplePkt with flowInfo := some "flow", appInstanceId := some i }
private def videoStart (i : String) : TrafficEvent :=
  { appId := some "video", packet := some (instancePkt i) }
private def firstInstance := measureTraffic instanceUrr {} (videoStart "a")
private def secondInstance := measureTraffic instanceUrr firstInstance.state (videoStart "b")

-- the start of a second instance of the same application is reported too
#guard (reportApplicationDetection instanceUrr firstInstance.state (videoStart "b")).isSome

-- the stop of one instance is reported with its own identifier
#guard (measureTraffic instanceUrr secondInstance.state
    { videoStart "a" with isAppStop := true }).reports.map
  (fun r => r.appDetectionInfo.bind (·.appInstanceId)) == [some "a"]

-- a stop that names no instance ends and reports every instance
#guard (measureTraffic instanceUrr secondInstance.state
    { appId := some "video", isAppStop := true }).reports.length == 2

private def tariffUrr : UrrConfig :=
  withTariffMonitoringTimes (createUrrForMonitoringKey 90 "mk-t") 100
private def tariffStep1 := measureTraffic tariffUrr {} { now := 50, volume := 300 }
private def tariffStep2 := measureTraffic tariffUrr tariffStep1.state { now := 100, volume := 50 }
#guard tariffStep2.state.volumeBeforeTariffChange == 300
#guard tariffStep2.state.measuredVolume == 50
#guard tariffStep2.reports.any (fun r => r.trigger == .tariffChange && r.volume == 300)

/-! ## Transport level marking (clause 5.4.13) -/

private def tlmFar : Far :=
  { farId := 500
    transportLevelMarking := some 18
    extendedTlm := [{ psiValues := [1, 2], dscp := 46 }] }

#guard (applyTransportMarking tlmFar true true { samplePkt with pduSetImportance := some 2 }).outerDscp
  == some 46
#guard (applyTransportMarking tlmFar false true { samplePkt with pduSetImportance := some 2 }).outerDscp
  == some 18

private def intermTlmFar : Far :=
  { farId := 501, tlmIndications := some { tlmip := true }, transportLevelMarking := some 24 }

#guard deriveIntermTlm intermTlmFar (some 34) (fun _ => some 10) == some 34
#guard deriveIntermTlm { intermTlmFar with tlmIndications := none } (some 34) (fun _ => some 10)
  == some 24
#guard deriveIntermTlm { farId := 502 } (some 34) (fun _ => some 10) == some 10

/-! ## Deferred PDR activation and deactivation (clause 5.4.14) -/

#guard evalDeferredActiveSingle none none 5 == true
#guard evalDeferredActiveSingle (some 10) none 5 == false
#guard evalDeferredActiveSingle (some 10) none 10 == true
#guard evalDeferredActiveSingle none (some 10) 5 == true
#guard evalDeferredActiveSingle none (some 10) 10 == false
#guard evalDeferredBothPassed 10 20 25 == false
#guard evalDeferredBothPassed 20 10 25 == true

example : evalDeferredBothPassed 10 20 25 = false := by decide
example : evalDeferredBothPassed 20 10 25 = true := by decide

/-! ## Packet rate enforcement (clause 5.4.15) -/

#guard packetRateUseCaseAllowed .apnRateControl true false == false
#guard packetRateUseCaseAllowed .apnRateControl true true == true
#guard packetRateUseCaseAllowed .smallDataRateControl true false == true

private def prIe : PacketRateIe :=
  { maxUl := some { maxPackets := 2, timeUnit := 60 }
    additionalMaxUl := some { maxPackets := 1, timeUnit := 60 } }

#guard effectiveMaxPackets prIe .ul == some 3

private def prQer : Qer :=
  { qerId := 600, packetRate := some prIe, controlIndications := { rcsr := true } }

private def prStatus : PacketRateStatus :=
  { remainingUl := some 1, validityTime := 10 }

private def prStep1 :=
  enforcePacketRateStep prQer { statusPhase := some prStatus } .ul 5 samplePkt
#guard prStep1.2 == .forward samplePkt
#guard prStep1.1.statusPhase.bind (·.remainingUl) == some 0

private def prStep2 :=
  enforcePacketRateStep prQer prStep1.1 .ul 5 samplePkt
#guard prStep2.2 == .discard

private def prStep3 :=
  enforcePacketRateStep prQer prStep2.1 .ul 10 samplePkt
#guard prStep3.2 == .forward samplePkt
#guard prStep3.1.statusPhase == none
#guard prStep3.1.ulCount == 1

/-- A new time period restarts the count. -/
private def prFull : PacketRateState := { ulCount := 3 }
#guard (enforcePacketRateStep prQer prFull .ul 30 samplePkt).2 == .discard
#guard (enforcePacketRateStep prQer prFull .ul 60 samplePkt).2 == .forward samplePkt

#guard (sessionReleasePacketRateReport prQer prStep3.1 30).isSome == true
#guard sessionReleasePacketRateReport (makeServingPlmnRateQer 601 { maxPackets := 5, timeUnit := 60 })
  prStep3.1 30 == none

private def s5s8Pdr : PccPdr :=
  { pdrId := 700, precedence := 10, sourceIf := .access, isS5S8Tunnel := true }
private def normalPdr : PccPdr :=
  { pdrId := 701, precedence := 10, sourceIf := .access, isS5S8Tunnel := false }
private def sdrcRes := attachSmallDataRateQer [s5s8Pdr, normalPdr] 710 prIe
#guard sdrcRes.1.head?.map (·.qerIds) == some []
#guard (sdrcRes.1.drop 1).head?.map (·.qerIds) == some [710]

private def mobRes := handleMobilityRateControl .fiveGsToEps prQer prIe none
#guard mobRes.queryPacketRateStatus == true
#guard mobRes.activeUseCase == .apnRateControl

/-! ## SNPN and RG QoS differentiation (clauses 5.4.16, 5.4.17) -/

private def nwuMap : NwuDscpMapping :=
  { nwuDscp := 34, n3iwfIp := "192.0.2.10", appId := some "nwu-app", targetDscp := some 46 }

private def rgRes := rgUeQosDiff 800 810 820 830 nwuMap false
#guard rgRes.1.n3iwfIp == some "192.0.2.10"
#guard rgRes.1.dscpFilter == some 34
#guard rgRes.2.1 == none
#guard rgRes.2.2.1.map (·.triggers.startOfTraffic) == some true
#guard (applySnpnDscpRemark rgRes.2.2.2 samplePkt).outerDscp == some 46

/-! ## Rate control provisioning and release status -/

private def apnConns : List PdnConnection :=
  [{ apn := "internet", pdrs := [normalPdr, s5s8Pdr] }, { apn := "ims", pdrs := [normalPdr] }]
#guard (attachApnRateQer false false apnConns "internet" 720 1 prIe).map
    (fun r => r.1.map (fun c => c.pdrs.map (·.qerIds))) == some [[[720], [720]], [[]]]
#guard attachApnRateQer true false apnConns "internet" 720 1 prIe == none

private def bothInEpc := attachApnAndSmallDataQers [s5s8Pdr, normalPdr] true 730 731 prIe prIe
private def bothIn5gc := attachApnAndSmallDataQers [s5s8Pdr, normalPdr] false 730 731 prIe prIe
#guard bothInEpc.map (fun r => r.1.map (·.qerIds)) == some [[730], [730]]
#guard bothIn5gc.map (fun r => r.1.map (·.qerIds)) == some [[], [731]]

private def reportQer : Qer :=
  { qerId := 740
    scope := .session
    packetRate := some { maxUl := some { maxPackets := 3, timeUnit := 60 } }
    controlIndications := { rcsr := true } }
#guard (sessionReleasePacketRateReport reportQer { ulCount := 2 } 30).map
    (fun r => (r.2.remainingUl, r.2.validityTime)) == some (some 1, 60)


end FiveGLean.TS29244.PccTests
