/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29244.Urr

/-!
# Tests for TS 29.244 clause 5.2.2 (Usage Reporting Rule handling)

Executable `#guard` and `decide` tests verifying threshold/quota handling,
usage measurement and reset, `UR-SEQN` numbering, Monitoring Time splits,
`MBQE`, `QUASF`/`FAR ID for Quota Action`, `NORP`, `NSPOC`, `LIUSA` linked
reports, EPC Credit Pooling, redundant transmission exclusion, session
deletion report splitting, and End Marker reception reporting.
-/

namespace FiveGLean.TS29244.UrrTests

open FiveGLean.TS29244 FiveGLean.TS29244.Urr

private def fullFeatures : UrrFeatures :=
  { mnop := true
    vtime := true
    quotaAction := true
    quasf := true
    nspoc := true
    norp := true
    creditPool := true }

private def sampleRule : UrrRule :=
  { urrId := 1
    method := { volum := true, durat := true, event := true }
    info := { measureNumberOfPackets := true }
    triggers := { volth := true, timth := true, eveth := true, perio := true }
    volume := { threshold := some 1000, quota := some 2000, subsequentThreshold := some 500 }
    time := { threshold := some 60, quota := some 120, inactivityDetectionTime := some 10 }
    event := { threshold := some 5, quota := some 10 }
    common := { measurementPeriod := some 30, quotaHoldingTime := some 20, quotaValidityTime := some 100 }
    farIdForQuotaAction := some 99
    quotaFarAction := some .buffer
    quotaExemptions := { appIds := ["emergency"], sdfFilters := ["permit-dns"] } }

-- 1. Threshold and quota pair combinations
#guard
  let p : ThresholdQuotaPair :=
    { threshold := some 100, quota := some 200, thresholdTrigger := true, quotaTrigger := false }
  evalPairThresholdQuota p 120 false ==
    { sendReport := true, stopForwarding := false, thresholdFired := true, quotaFired := false } &&
  evalPairThresholdQuota p 200 true ==
    { sendReport := false, stopForwarding := true, thresholdFired := false, quotaFired := false }

#guard
  let p : ThresholdQuotaPair :=
    { threshold := some 100, quota := some 200, thresholdTrigger := true, quotaTrigger := true }
  evalPairThresholdQuota p 100 false ==
    { sendReport := true, stopForwarding := false, thresholdFired := true, quotaFired := false } &&
  evalPairThresholdQuota p 200 true ==
    { sendReport := true, stopForwarding := true, thresholdFired := false, quotaFired := true }

example :
    evalPairThresholdQuota { quota := some 500 } 500 false =
      { sendReport := true, stopForwarding := true, thresholdFired := false, quotaFired := true } := by
  decide

-- 2. Measurement, redundant packet exclusion, report generation, and UR-SEQN
#guard
  let s0 := initUrrState sampleRule [10]
  let obs1 : PacketObservation :=
    { dir := .uplink, octetsBeforeQos := 600, octetsAfterQos := 500, eventCount := 2 }
  let obsRed : PacketObservation :=
    { dir := .uplink, octetsBeforeQos := 600, octetsAfterQos := 500, isRedundant := true }
  let obs2 : PacketObservation :=
    { dir := .downlink, octetsBeforeQos := 700, octetsAfterQos := 600, eventCount := 3 }
  let s1 := measureUsage s0 obs1
  let s2 := measureUsage s1 obsRed
  let s3 := measureUsage s2 obs2
  let trigs := detectReportingTriggers s3
  let (rep1, s4) := generateReport fullFeatures s3 trigs
  let (rep2, _) := generateReport fullFeatures s4 { perio := true }
  s2 == s1 &&
  trigs.volth && trigs.eveth &&
  rep1.urSeqn == 0 &&
  rep2.urSeqn == 1 &&
  rep1.volumeMeasurement == some
    { total := 1100, uplink := 500, downlink := 600,
      totalPackets := some 2, uplinkPackets := some 1, downlinkPackets := some 1 } &&
  rep1.eventMeasurement == some 5 &&
  s4.counts.isZero &&
  s4.activeVolumeThreshold == some 1000 &&
  s4.activeVolumeQuota == some 900 &&
  rep1.toSessionUsageReport == { urrId := 1, volume := 1100 }

-- 3. Non-threshold report subtracts reported usage from active threshold
#guard
  adjustThresholdAfterReport false (some 1000) (some 1000) 400 == some 600 &&
  adjustThresholdAfterReport true (some 1000) (some 600) 600 == some 1000

-- 4. Suppressed triggers omit measurement information
#guard
  let s0 := initUrrState sampleRule [10]
  let s1 := measureUsage s0 { dir := .uplink, octetsBeforeQos := 300, octetsAfterQos := 300 }
  let (rDroth, _) := generateReport fullFeatures s1 { droth := true }
  let (rStart, _) := generateReport fullFeatures s1 { start := true }
  let (rMacar, _) := generateReport fullFeatures s1 { macar := true }
  let (rIpmjl, _) := generateReport fullFeatures s1 { ipmjl := true }
  rDroth.volumeMeasurement.isNone && rStart.volumeMeasurement.isNone &&
  rMacar.durationMeasurement.isNone && rIpmjl.eventMeasurement.isNone

-- 5. Zero quota with QUASF exemption, buffer action, and non-zero resume
#guard
  let s0 := initUrrState sampleRule [10]
  let s1 := measureUsage s0 { dir := .downlink, octetsBeforeQos := 250, octetsAfterQos := 250 }
  let (decExempt, _, _) := handleZeroQuota fullFeatures s1 (some "emergency") none
  let (decBuf, optRep, s2) := handleZeroQuota fullFeatures s1 (some "video") none
  let (decResume, released, s3) := handleNonZeroQuotaResume s2 1500
  decExempt == .normalFar &&
  decBuf == .quotaActionFar 99 (some .buffer) &&
  optRep.isSome && s2.bufferingTraffic &&
  decResume == .normalFar && released && !s3.bufferingTraffic && !s3.quotaExhausted

-- 6. Monitoring Time split & MBQE before/after QoS split
#guard
  let s0 := initUrrState sampleRule [10]
  let bef : UrrCounters := { volumeAfterQos := { total := 400, uplink := 400 } }
  let aft : UrrCounters := { volumeAfterQos := { total := 200, downlink := 200 } }
  let (reps, s1) := buildMonitoringTimeReports fullFeatures s0 bef aft
  reps.length == 2 &&
  reps.map (·.usageInfo) == [some .beforeMonitoringTime, some .afterMonitoringTime] &&
  s1.activeVolumeThreshold == some 300

#guard
  let mbqeRule : UrrRule :=
    { sampleRule with info := { sampleRule.info with beforeQosEnforcement := true } }
  let s0 := initUrrState mbqeRule [10]
  let s1 := measureUsage s0 { dir := .downlink, octetsBeforeQos := 800, octetsAfterQos := 500 }
  let (reps, s2) := buildQosEnforcementReports fullFeatures s1 { volth := true }
  reps.length == 2 &&
  reps.map (·.usageInfo) == [some .afterQos, some .beforeQos] &&
  (reps.head?.bind (·.volumeMeasurement)).map (·.total) == some 500 &&
  s2.nextSeqn == 2

-- 7. IDT, CTP (includes last empty BTI), DTP
#guard
  let ctpRule : UrrRule :=
    { sampleRule with
      triggers := { envcl := true }
      time := { quotaMechanism := some { intervalType := .ctp, baseTimeInterval := 10 } } }
  let s0 := initUrrState ctpRule [10]
  let (s1, e1) := stepCtpInterval s0 10 true
  let (s2, e2) := stepCtpInterval s1 10 false
  let (s3, e3) := stepCtpInterval s2 10 true
  !e1 && e2 && !e3 &&
  s1.counts.duration == 10 &&
  s2.counts.duration == 20 && s2.timeSuspended &&
  s3.counts.duration == 30 && !s3.timeSuspended

#guard
  let dtpRule : UrrRule :=
    { sampleRule with
      triggers := { envcl := true }
      time := { quotaMechanism := some { intervalType := .dtp, baseTimeInterval := 5 } } }
  let s0 := initUrrState dtpRule [10]
  let (s1, e1) := stepDtpInterval s0 5 true
  e1 && s1.counts.duration == 5

-- 8. NORP, deactivation, NSPOC, remove URR / last PDR
#guard
  let norpRule : UrrRule := { sampleRule with numberOfReports := some 2 }
  let s0 := initUrrState norpRule [10]
  let (_, s1) := generateReport fullFeatures s0 { perio := true }
  let (_, s2) := generateReport fullFeatures s1 { perio := true }
  let s3 := resumeAfterNorp s2 (.setLimit 3)
  let s4 := updateNumberOfReports s3 .nullLength
  !s1.inactive && s2.inactive && !canGenerateTriggeredReport fullFeatures s2 &&
  !s3.inactive && s3.activeNumberOfReports == some 3 &&
  s4.activeNumberOfReports.isNone

#guard
  let s0 := initUrrState sampleRule [10]
  let s1 := measureUsage s0 { dir := .uplink, octetsBeforeQos := 150, octetsAfterQos := 150 }
  let (repInam, sInam) := setInactiveMeasurement s1 true
  let (repRm, sRm) := removeUrr fullFeatures s1
  let (repPdr, sPdr) := removePdr fullFeatures s1 10
  repInam.isNone && sInam.inactive && sInam.counts == s1.counts &&
  repRm.isSome && sRm.counts.isZero && sRm.inactive &&
  repPdr.isSome && sPdr.associatedPdrs.isEmpty && sPdr.inactive

#guard
  let aspocRule : UrrRule := { sampleRule with info := { aspoc := true } }
  let s0 := initUrrState aspocRule [10]
  let paused := applySessionPauseFlags fullFeatures { sumpc := true } [s0]
  let resumed := applySessionPauseFlags fullFeatures { rumuc := true } paused
  (paused.head?.map (·.inactive)) == some true &&
  (resumed.head?.map (·.inactive)) == some false

-- 9. Linked usage reports (LIUSA)
#guard
  let uY : UrrState :=
    measureUsage (initUrrState { urrId := 10, method := { volum := true } } [1])
      { dir := .uplink, octetsBeforeQos := 100, octetsAfterQos := 100 }
  let uX1 : UrrState :=
    measureUsage
      (initUrrState { urrId := 11, method := { volum := true }, triggers := { liusa := true }, linkedUrrIds := [10] } [1])
      { dir := .uplink, octetsBeforeQos := 40, octetsAfterQos := 40 }
  let uX2 : UrrState :=
    measureUsage
      (initUrrState { urrId := 12, method := { volum := true }, triggers := { liusa := true }, linkedUrrIds := [10] } [1])
      { dir := .downlink, octetsBeforeQos := 60, octetsAfterQos := 60 }
  let (reps, _) := generateReportsWithLinks fullFeatures [uY, uX1, uX2] 10 { volth := true }
  reps.map (·.urrId) == [10, 11, 12] &&
  (reps.drop 1).all (·.triggers.liusa)

-- 10. EPC Credit Pooling (RFC 4006 formula)
#guard
  let m1 : UrrRule := { urrId := 1, method := { volum := true } }
  let m2 : UrrRule := { urrId := 2, method := { volum := true } }
  let entries : List AggregatedUrrEntry :=
    [{ urrId := 1, multiplier := 2, quota := 50 },
     { urrId := 2, multiplier := 3, quota := 40 }]
  let (pool, members) :=
    createCreditPoolUrr 100 { volum := true } { volqu := true } entries [m1, m2]
  let s1 := measureUsage (initUrrState m1) { dir := .uplink, octetsBeforeQos := 60, octetsAfterQos := 60 }
  let s2 := measureUsage (initUrrState m2) { dir := .uplink, octetsBeforeQos := 40, octetsAfterQos := 40 }
  let ev := evalCreditPool pool [s1, s2] false
  pool.volume.quota == some 220 &&
  members.all (fun r => r.triggers.liusa && r.linkedUrrIds.contains 100) &&
  ev.aggregatedUsage == 240 &&
  ev.generateReport &&
  ev.stopForwardingUrrs == [1, 2]

-- 11. Session deletion with ARDR, AURI, PSDBU, and PURU
#guard
  let s1 := measureUsage (initUrrState sampleRule [1]) { dir := .uplink, octetsBeforeQos := 100, octetsAfterQos := 100 }
  let s2 := measureUsage (initUrrState { sampleRule with urrId := 2 } [2]) { dir := .downlink, octetsBeforeQos := 200, octetsAfterQos := 200 }
  let s3 := measureUsage (initUrrState { sampleRule with urrId := 3 } [3]) { dir := .uplink, octetsBeforeQos := 300, octetsAfterQos := 300 }
  let (resp, extras, _) := terminateSessionReports fullFeatures [s1, s2, s3] 1 true true true
  resp.cause == .moreUsageReportToSend &&
  resp.inlineReports.length == 1 &&
  resp.additionalInfo == some { auri := true, totalAdditionalReports := none } &&
  resp.puru && cpShouldWaitBeforeDelete resp &&
  (extras.head?.bind (·.additionalInfo.totalAdditionalReports)) == some 2 &&
  (extras.getLast?.map (·.psdbu)) == some true &&
  !cpCanFinalizeSessionDeletion resp false 1 false &&
  !cpCanFinalizeSessionDeletion resp true 2 false &&
  cpCanFinalizeSessionDeletion resp true 2 true &&
  cpCanFinalizeSessionDeletion { resp with puru := false } true 0 false

-- 12. End Marker reception reporting
#guard
  let setup := setupEndMarkerIUpf 1 11 2 12 20
  let s0 := initUrrState setup.urr [2]
  let s1 := measureUsage s0 { dir := .downlink, octetsBeforeQos := 500, octetsAfterQos := 500 }
  let emRes := handleEndMarkerReception fullFeatures s1
    { dir := .downlink, octetsBeforeQos := 0, octetsAfterQos := 0, isEndMarker := true }
  let farAfter := releaseBufferedDlFar setup.bufferedFar
  setup.message == .sessionEstablishment &&
  setup.bufferedFar.applyAction == .buff &&
  setup.forwardedFar.applyAction == .forw &&
  emRes.packetDiscarded &&
  (emRes.report.map (·.triggers.emrre)) == some true &&
  farAfter.applyAction == .forw

end FiveGLean.TS29244.UrrTests
