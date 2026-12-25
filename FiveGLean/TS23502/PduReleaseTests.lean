/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23502.PduRelease

/-! Executable checks for TS 23.502 clauses 4.3.4 and 4.3.5 (`PduRelease`). -/

namespace FiveGLean.TS23502

open FiveGLean.TS23501

private def sampleUpf1 : RelUpfSession :=
  { upfId := 1, n4SessionId := 100, tunnelIds := [10, 11], pendingPackets := 5,
    contextActive := true, usageReporting := false, n19Group := some 7,
    supportsCnTl := true, cnTlStreams := [42], smallDataRateStatus := some 3 }

private def sampleUpf2 : RelUpfSession :=
  { upfId := 2, n4SessionId := 101, tunnelIds := [20], pendingPackets := 2,
    contextActive := true, usageReporting := true, apnRateStatus := some 9 }

private def sampleSession : RelSessionState :=
  { sessionId := 5, supi := 1001, dnn := 1, snssai := 2, access := .threeGpp,
    pduType := .ipv6, sscMode := .m2, cmState := .connected, nonRoaming := true,
    upActive := true, cpCiotEnabled := false, dynamicPcc := true,
    lastForDnnSnssai := true, ipPrefixes := [0x20010001, 0x20010002],
    upfs := [sampleUpf1, sampleUpf2], accessResources := [301, 302],
    smfEventSubs := [901], pcfPolicyActive := true,
    udmSdmSubscribed := true, udrSubscribed := true,
    udmUecmRegistered := true, udrContextPresent := true,
    nefConnectionActive := true,
    tsn := { tsnSupported := true, uniStreams := [1],
             cnTlSupported := true, cnTlStreams := [42],
             anTlSupported := true, anTlStreams := [55] },
    sliceUsageControl := true, otherSessionsOnSnssai := 0 }

-- Clause 4.3.4.1 and 4.3.4.2: release clears all resources and reports rate statuses.
#guard (relExecuteNonRoaming sampleSession .normal false true true).1.holdsNoResources == true
#guard (relExecuteNonRoaming sampleSession .normal false true true).1.amfSmallDataRateStatus == some 3
#guard (relExecuteNonRoaming sampleSession .normal false true true).1.amfApnRateStatus == some 9
#guard (relExecuteNonRoaming sampleSession .normal false true true).1.tsn.cnTlConfirmed == true
#guard (relExecuteNonRoaming sampleSession .normal false true true).1.tsn.anTlConfirmed == true
#guard (relExecuteNonRoaming sampleSession .sliceInactivity true true true).1.amfSnssaiRemoved == true
#guard (relExecuteNonRoaming sampleSession .sliceInactivity false true true).1.amfSliceTimerRunning == true
-- An idle UE whose N1 command is skipped keeps its context
#guard (relExecuteNonRoaming { sampleSession with cmState := .idle } .normal false true
  true).1.ueContextPresent == true

-- N19 release only when last session in the 5G VN group.
#guard (relReleaseN19IfLast sampleUpf1 1).n19Group == some 7
#guard (relReleaseN19IfLast sampleUpf1 0).n19Group == none

-- N2 release request inclusion rules.
#guard relIncludeN2Release true false == true
#guard relIncludeN2Release false false == false
#guard relIncludeN2Release true true == false

-- Skip indicator omitted for SSC mode 2 re-establishment.
#guard relComputeSkipIndicator .sscMode2Reestablish == false
#guard relComputeSkipIndicator .normal == true

-- The AMF releases the SM context alone only when no SM signalling is needed.
#guard relAmfReleaseSmContextAllowed false false == true
#guard relAmfReleaseSmContextAllowed true false == false

-- Alternative S-NSSAI populated for slice replacement.
#guard (relBuildCommand 5 (.sliceReplacement ⟨some 11, some 12⟩)).alternativeSnssai ==
  some ⟨some 11, some 12⟩

-- AMF dispatch rules.
#guard relAmfDispatch { sampleSession with cmState := .idle }
  (relSmfToAmf { sampleSession with cmState := .idle } .normal) == .skippedNotTransferred
#guard relAmfDispatch { sampleSession with cmState := .idle }
  (relSmfToAmf { sampleSession with cmState := .idle } .sscMode2Reestablish) == .initiateServiceRequest
#guard relAmfDispatch { sampleSession with cpCiotEnabled := true }
  (relSmfToAmf { sampleSession with cpCiotEnabled := true } .normal) == .transmitNasOnly
#guard relAmfDispatch sampleSession (relSmfToAmf sampleSession .normal) == .sendN2AndN1ToRan

-- RAN step 5/6 and acknowledgement orderings.
#guard relRanReleaseStep true true 1234 == ⟨true, true, some 1234⟩
#guard relRanReleaseStep false true 1234 == ⟨false, true, none⟩
#guard relAckOrderValid .ranAckThenUeAck == true
#guard relAckOrderValid .ueAckThenRanAck == true

-- Clause 4.3.4.3: home-routed roaming release clears both UPFs and all contexts.
private def sampleHr : RelHrState :=
  { sessionId := 6, vUpf := sampleUpf1, hUpf := sampleUpf2,
    ipPrefixes := [0x20010003], accessResources := [401] }

#guard (relExecuteHomeRouted sampleHr .ueInitiated).holdsNoResources == true
#guard (relExecuteHomeRouted sampleHr .ueInitiated).vUpfStopUlForwarding == true
#guard (relExecuteHomeRouted sampleHr .hplmnPcfInitiated).hUpfStopDlForwarding == true
#guard (relHrBuildCommand 6 (some 21) none).alternativeSnssai == some ⟨some 21, none⟩

-- Clause 4.3.5.1: SSC mode 2 break-before-make.
private def s2Init : Ssc2State := { oldSessionId := 1, oldPsa := 10 }
private def s2Decided : Ssc2State := ssc2Step s2Init (.smfDecidesChange true (some 77))
private def s2Released : Ssc2State := ssc2Step s2Decided .releaseOldSession
private def s2Done : Ssc2State := ssc2Step s2Released (.ueReestablish 2 20)

#guard (ssc2Step s2Decided (.ueReestablish 2 20)).newEstablished == false
#guard s2Done.oldReleased == true && s2Done.newEstablished == true
#guard s2Done.trace ==
  [.activeOnOldPsa, .anchorChangeDecided, .oldSessionReleased, .newSessionEstablished]

-- Clause 4.3.5.2: SSC mode 3 multiple sessions make-before-break.
private def s3Init : Ssc3MultiState := { oldSessionId := 1, oldPsa := 10, oldSmf := 100 }
private def s3Mod : Ssc3MultiState := ssc3MultiStep s3Init (.sendModCommand true)
private def s3New : Ssc3MultiState := ssc3MultiStep s3Mod (.establishNewSession 2 20 101 true)
private def s3Flush : Ssc3MultiState := ssc3MultiStep s3New (.lateAfResponse .positive)
private def s3Done : Ssc3MultiState := ssc3MultiStep s3Flush .releaseOldSession

#guard ssc3MultiMayReallocSmf true true == false
#guard ssc3MultiMayReallocSmf false true == true
#guard (ssc3MultiStep s3Mod .releaseOldSession).oldReleased == false
#guard s3New.psa2Buffering == true
#guard s3Flush.psa2Buffering == false
#guard s3Done.newEstablished == true && s3Done.oldReleased == true
#guard (ssc3MultiEarlyAfCheck s3Mod .negative).phase == .stoppedByAf

-- Clause 4.3.5.3: SSC mode 3 IPv6 multi-homing.
#guard (ssc3MhSelectBp [⟨1, 5, 6⟩, ⟨2, 2, 3⟩, ⟨3, 4, 4⟩]).map (·.upfId) == some 2

private def mhInit : Ssc3MhState :=
  { supi := 1001, dnn := 1, snssai := 2, oldPsa := 10, oldPrefix := 0xA001,
    oldValidLifetime := 9000,
    bsfEntries := [⟨1001, 1, 2, 0xA001, 1⟩] }
private def mhEst : Ssc3MhState := ssc3MhEstablishNewAnchor mhInit 20 0xA002 30 true
private def mhDep : Ssc3MhState := ssc3MhUpdateValidLifetime mhEst 120
private def mhRel : Ssc3MhState := ssc3MhReleaseOldPsa mhDep
private def mhFin : Ssc3MhState := ssc3MhFinish mhRel true true

#guard mhDep.oldPreferredLifetime == 0 && mhDep.oldValidLifetime == 120
#guard mhRel.oldPsaReleased == true
#guard mhRel.bsfEntries == [⟨1001, 1, 2, 0xA002, 1⟩]
#guard mhFin.bpUpf == none && mhFin.psa2Buffering == false

-- Clause 4.3.5.4: add additional PSA and BP or UL CL.
private def addMh : SscAddPsaState :=
  { mode := .ipv6MultiHoming, psa1 := 1, psa2 := 2,
    psa1Prefix := some 0x100, psa2Prefix := some 0x200 }
#guard (sscAddPsaInstallFilters addMh 99 0x10 0x20).filters.length == 2
#guard (sscAddPsaReconfigUe addMh true).ueReconfiguredForPsa1 == true

-- Clause 4.3.5.5: remove additional PSA and BP or UL CL.
private def remState : SscRemovePsaState :=
  { mode := .ipv6MultiHoming, psa1 := sampleUpf1, psa2 := sampleUpf2,
    bpOrUlCl := some sampleUpf1, psa1Prefix := some 0x100 }
#guard (sscRemovePsaExecute remState true).psa1.isCleared == true
#guard (sscRemovePsaExecute remState true).pcfNotifiedRelease == true

-- Clause 4.3.5.6: change additional PSA.
private def chgState : SscChangeAddPsaState :=
  { mode := .ulCl, psa0 := 0, psa1 := sampleUpf1, psa2 := sampleUpf2, bpOrUlCl := 99,
    filters := [⟨1, 2, none⟩] }
#guard (sscChangeAddPsaReleasePsa1 chgState).psa1.isCleared == true
#guard (sscChangeAddPsaReleasePsa1 { chgState with filters := [⟨1, 1, none⟩] }).psa1.contextActive == true

-- Clause 4.3.5.7: simultaneous change of BP/UL CL and additional PSA.
private def simState : SscSimChangeState :=
  { mode := .ulCl, psa1 := 1, sourceBp := 10, sourcePsa2 := sampleUpf1 }
private def simInstalled : SscSimChangeState := sscSimInstallTargetFilters simState sampleUpf1 sampleUpf2 1 2 3
#guard simInstalled.filters.length == 3
#guard (sscSimLateAfUlCl simInstalled .negative true).targetBp == none
#guard (sscSimLateAfUlCl simInstalled .negative true).targetPsa3 == none
#guard !(sscSimEarlyAf simInstalled .negative false).stopped
#guard (sscSimEarlyAf simInstalled .negative true).stopped
#guard !(sscSimLateAfUlCl simInstalled .negative false).stopped
#guard !(sscSimLateAfMh simInstalled .negative false).stopped
#guard sscEthShouldRelocate .ethernet true false true
#guard !sscEthShouldRelocate .ethernet true false false

-- Clause 4.3.5.8: Ethernet PSA relocation.
private def ethState : SscEthRelocState :=
  { sourceUpf := sampleUpf1, ethContext := { macs := [(0xAABBCC, [10])] }, handover := true }
private def ethDone : SscEthRelocState := sscEthRelocExecute ethState sampleUpf2 50
#guard ethDone.expectEndMarker == false
#guard ethDone.dnForwardingUpdated == true
#guard ethDone.sourceUpf.isCleared == true

-- Type-checked proof invocations.
example : (relExecuteNonRoaming sampleSession .normal false true true).1.holdsNoResources = true := by
  decide

example : ssc2Step s2Decided (.ueReestablish 2 20) = s2Decided := by
  exact ssc2_no_skip_release s2Decided 2 20 rfl

example : ssc3MultiStep s3Mod .releaseOldSession = s3Mod := by
  exact ssc3Multi_no_premature_release s3Mod rfl

example : (sscEthHandoverSignal ethState true).expectEndMarker = false := by
  decide

-- A Control Plane CIoT session is released over NAS only.
#guard relRanStepsRun (relSmfToAmf { sampleSession with cpCiotEnabled := true } .normal) == false
#guard relRanReleaseIndication 5 true == some 5
#guard relRanReleaseIndication 5 false == none
-- Any release needing N1 signalling is allowed, the named procedures being examples only.
#guard relAmfReleaseIndicationAllowed true none
#guard !relAmfReleaseIndicationAllowed false none
#guard relAmfReleaseIndicationAllowed false (some .mwabBhInvalid)
#guard !relAmfReleaseIndicationAllowed false (some .nsReauthFailure)
#guard relPcfRequestRelease 5 true == some { sessionId := 5 }
#guard (sscSimSendEarlyNotif simState none true).earlyNotifSent == false
#guard sscEthSourceStillDelivers 3 5 == true
#guard sscEthSourceStillDelivers 5 5 == false

-- Split trigger and reason helper checks.
#guard relSmfExternalOrPolicyTrigger .dnCancelAuth == true
#guard relSmfInactivityTrigger false true true .sliceUsageControlInactivity == false
#guard relSmfInactivityTrigger true false true .sliceUsageControlInactivity == true
#guard relAmfSliceOrAuthReleaseAllowed true .nsReauthFailure == true
#guard relAmfOptimizationOrAccessReleaseAllowed true .mbsrUnauthorized == true
#guard relAmfLadnReleaseAllowed false .ladnServiceAreaRemoved == false

-- The SMF may, but need not, decide the valid lifetime from its local configuration.
#guard ssc3MhSignalledValidLifetime true (some 30) 60 == 30
#guard ssc3MhSignalledValidLifetime false (some 30) 60 == 60
#guard ssc3MhSignalledValidLifetime true none 60 == 60

end FiveGLean.TS23502
