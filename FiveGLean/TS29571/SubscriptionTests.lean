/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29571.Subscription

/-!
# TS 29.571 clause 5.4 (first half): tests

Computable `#guard` and `example ... := by decide` checks covering simple data
types (clause 5.4.2), enumerations (clause 5.4.3), and structured data types
(clause 5.4.4) of `FiveGLean.TS29571.Subscription`.
-/

namespace FiveGLean.TS29571.SubscriptionTests

/-! ## Simple data types (clause 5.4.2) -/

#guard isValidApplicationId "app-1"
#guard !isValidApplicationId ""
#guard isValidApplicationIdRm none

#guard isValidPduSessionId 0
#guard isValidPduSessionId 255
#guard !isValidPduSessionId 256
#guard !isValidPduSessionId (-1)
#guard PduSessionId.isCnReserved 64
#guard PduSessionId.isCnReserved 95
#guard !PduSessionId.isCnReserved 63
#guard !PduSessionId.isCnReserved 96

#guard isValidMcc "262"
#guard !isValidMcc "26"
#guard !isValidMcc "2620"
#guard isValidMnc "01"
#guard isValidMnc "720"
#guard !isValidMnc "1"
#guard !isValidMnc "1234"
#guard formatMnc3? "01" == some "001"
#guard formatMnc3? "720" == some "720"
#guard formatMnc3? "1" == none

#guard isValidTac "4305"
#guard isValidTac "63F84B"
#guard isValidTac "63f84b"
#guard !isValidTac "430"
#guard !isValidTac "43051"
#guard !isValidTac "430G"
#guard encodeLegacyTac? 0x4305 == some "4305"
#guard encodeExtendedTac? 0x63F84B == some "63F84B"
#guard encodeLegacyTac? 0x10000 == none
#guard decodeHex? "63F84B" == some 0x63F84B

#guard isValidEutraCellId "5BD6007"
#guard !isValidEutraCellId "5BD600"
#guard encodeEutraCellId? 0x5BD6007 == some "5BD6007"

#guard isValidNrCellId "225BD6007"
#guard !isValidNrCellId "25BD6007"
#guard encodeNrCellId? 0x225BD6007 == some "225BD6007"

#guard isValidN3IwfId "5BD6"
#guard !isValidN3IwfId ""
#guard encodeN3IwfId 16 0x5BD6 == "5BD6"
#guard encodeN3IwfId 16 0x00D6 == "00D6"
#guard isValidWAgfId "5BD6"
#guard encodeWAgfId 16 0x5BD6 == "5BD6"
#guard encodeWAgfId 16 0x00D6 == "00D6"
#guard isValidTngfId "5BD6"
#guard encodeTngfId 16 0x5BD6 == "5BD6"
#guard encodeTngfId 16 0x00D6 == "00D6"

#guard isValidNgeNbId "SMacroNGeNB-34B89"
#guard isValidNgeNbId "MacroNGeNB-12345"
#guard isValidNgeNbId "LMacroNGeNB-123456"
#guard !isValidNgeNbId "MacroNGeNB-1234"
#guard !isValidNgeNbId "LMacroNGeNB-12345"
#guard encodeNgeNbId? .sMacro 0x34B89 == some "SMacroNGeNB-34B89"

#guard isValidENbId "SMacroeNB-34B89"
#guard isValidENbId "MacroeNB-12345"
#guard isValidENbId "LMacroeNB-123456"
#guard isValidENbId "HomeeNB-1234567"
#guard !isValidENbId "HomeeNB-123456"
#guard encodeENbId? .sMacro 0x34B89 == some "SMacroeNB-34B89"

#guard isValidNid "000007ed9d5"
#guard !isValidNid "000007ed9d"
#guard isValidNidRm none

#guard isValidNfSetId "setxyz.smfset.5gc.mnc012.mcc345"
#guard isValidNfSetId "set12.pcfset.5gc.mnc012.mcc345"
#guard isValidNfSetId "setA-1.amfset.5gc.nid000007ed9d5.mnc012.mcc345"
#guard !isValidNfSetId "setbad-.smfset.5gc.mnc012.mcc345"
#guard !isValidNfSetId "set12.smfset.5gc.mnc12.mcc345"
#guard NfSetId.equiv "setXYZ.SMFset.5gc.mnc012.mcc345" "setxyz.smfset.5gc.mnc012.mcc345"

#guard isValidNfServiceSetId
  "setxyz.snnsmf-pdusession.nfi54804518-4191-46b3-955c-ac631f953ed8.5gc.mnc012.mcc345"
#guard isValidNfServiceSetId
  "set2.snnpcf-smpolicycontrol.nfi54804518-4191-46b3-955c-ac631f953ed8.5gc.mnc012.mcc345"
#guard isValidNfServiceSetId
  "set2.snnpcf-smpolicycontrol.nfi54804518-4191-46b3-955c-ac631f953ed8.5gc.nid000007ed9d5.mnc012.mcc345"
#guard !isValidNfServiceSetId
  "set2-.snnpcf-smpolicycontrol.nfi54804518-4191-46b3-955c-ac631f953ed8.5gc.mnc012.mcc345"
#guard NfServiceSetId.equiv
  "SET2.snnpcf-smpolicycontrol.nfi54804518-4191-46B3-955C-AC631F953ED8.5gc.mnc012.mcc345"
  "set2.snnpcf-smpolicycontrol.nfi54804518-4191-46b3-955c-ac631f953ed8.5gc.mnc012.mcc345"

#guard isValidTypeAllocationCode "35678901"
#guard !isValidTypeAllocationCode "3567890"
#guard isValidHfcNId "123456"
#guard !isValidHfcNId "1234567"

#guard isValidGli "QUJD"
#guard base64DecodedLen? "QUJD" == some 3
#guard base64DecodedLen? "QUI=" == some 2
#guard base64DecodedLen? "QQ==" == some 1
#guard !isValidGli (String.ofList (List.replicate 204 'A')) -- 153 bytes > 150
#guard isValidGli (String.ofList (List.replicate 200 'A'))  -- 150 bytes == 150

#guard isValidGci "cable.line-01"
#guard !isValidGci ".leading-dot"
#guard !isValidGci "bad@char"

#guard isValidRelayServiceCode 0
#guard isValidRelayServiceCode 16777215
#guard !isValidRelayServiceCode 16777216

#guard isValidFiveGPrukId "rid12.pid1a2B@prose-cp.5gc.mnc01.mcc262.3gppnetwork.org"
#guard !isValidFiveGPrukId "rid12345.pid1a@prose-cp.5gc.mnc01.mcc262.3gppnetwork.org"
#guard !isValidFiveGPrukId "rid1.pid@prose-cp.5gc.mnc01.mcc262.3gppnetwork.org"

#guard isValidNsagId 0
#guard isValidNsagId 255
#guard !isValidNsagId 256
#guard isValidNsagIdRm none

#guard isValidOffloadIdentifier "262-01-00A17C01-v3"
#guard isValidOffloadIdentifier "302-720-00A17C01"
#guard !isValidOffloadIdentifier "262-01-00A17C01-v100"
#guard !isValidOffloadIdentifier "262-01-00A17C0"
#guard OffloadIdentifier.overwrites "262-01-00A17C01-v4" "262-01-00A17C01-v3"
#guard !OffloadIdentifier.overwrites "262-01-00A17C01-v3" "262-01-00A17C01-v3"

#guard isValidOverloadControlInfoBasic
  "Timestamp: \"Tue, 04 Feb 2020 08:49:37 GMT\"; Period-of-Validity: 75s"
#guard !isValidOverloadControlInfoBasic "Overload Control Information: Period-of-Validity: 75s"

/-! ## Enumerations (clause 5.4.3) -/

example : AccessType.ofString? AccessType.accessNon3gpp.toString = some .accessNon3gpp := by decide
example : RatType.ofString? RatType.lteM.toString = some .lteM := by decide
example : RatType.ofString? RatType.hspaEvolution.toString = some .hspaEvolution := by decide
example : PduSessionType.ofString? PduSessionType.ethernet.toString = some .ethernet := by decide
example : UpIntegrity.ofString? UpIntegrity.notNeeded.toString = some .notNeeded := by decide
example : UpConfidentiality.ofString? UpConfidentiality.preferred.toString = some .preferred := by
  decide
example : SscMode.ofString? SscMode.sscMode3.toString = some .sscMode3 := by decide
example : DnaiChangeType.ofString? DnaiChangeType.earlyLate.toString = some .earlyLate := by decide
example : RestrictionType.ofString? RestrictionType.notAllowedAreas.toString =
    some .notAllowedAreas := by decide
example : CoreNetworkType.ofString? CoreNetworkType.cn5gc.toString = some .cn5gc := by decide
example : PresenceState.ofString? PresenceState.inArea.toString = some .inArea := by decide
example : StationaryIndication.ofString? StationaryIndication.stationary.toString =
    some .stationary := by decide
example : ScheduledCommunicationType.ofString? ScheduledCommunicationType.bidirectional.toString =
    some .bidirectional := by decide
example : TrafficProfile.ofString? TrafficProfile.dualTransUlFirst.toString =
    some .dualTransUlFirst := by decide
example : LcsServiceAuth.ofString? LcsServiceAuth.notificationAndVerificationOnly.toString =
    some .notificationAndVerificationOnly := by decide
example : UeAuth.ofString? UeAuth.authorized.toString = some .authorized := by decide
example : DlDataDeliveryStatus.ofString? DlDataDeliveryStatus.discarded.toString =
    some .discarded := by decide
example : AuthStatus.ofString? AuthStatus.eapSuccess.toString = some .eapSuccess := by decide
example : LineType.ofString? LineType.pon.toString = some .pon := by decide
example : NotificationFlag.ofString? NotificationFlag.retrieval.toString = some .retrieval := by
  decide
example : TransportProtocol.ofString? TransportProtocol.udp.toString = some .udp := by decide
example : SatelliteBackhaulCategory.ofString? SatelliteBackhaulCategory.nonSatellite.toString =
    some .nonSatellite := by decide
example : BufferedNotificationsAction.ofString? BufferedNotificationsAction.dropOld.toString =
    some .dropOld := by decide
example : SubscriptionAction.ofString? SubscriptionAction.continueWithMuting.toString =
    some .continueWithMuting := by decide
example : SnssaiStatus.ofString? SnssaiStatus.available.toString = some .available := by decide
example : TerminationIndication.ofString? TerminationIndication.allUesTermination.toString =
    some .allUesTermination := by decide
example : DelayMeasurementProtocol.ofString? DelayMeasurementProtocol.stamp.toString =
    some .stamp := by decide
example : CagProvisionOperation.ofString? CagProvisionOperation.replace.toString =
    some .replace := by decide

#guard UpIntegrity.required.allowsProtectionState true
#guard !UpIntegrity.required.allowsProtectionState false
#guard UpIntegrity.notNeeded.allowsProtectionState false
#guard !UpIntegrity.notNeeded.allowsProtectionState true
#guard DnaiChangeType.earlyLate.validForSubscription
#guard !DnaiChangeType.earlyLate.validForNotification
#guard DnaiChangeType.early.validForNotification

def mutedState : SubscriptionMuteState Nat := { active := true, muted := true, buffered := [1, 2] }
#guard (mutedState.onEvent 3).1.buffered == [1, 2, 3]
#guard (NotificationFlag.retrieval.apply mutedState).1.muted == true
#guard (NotificationFlag.retrieval.apply mutedState).2 == [1, 2]
#guard (BufferedNotificationsAction.dropOld.apply [1, 2, 3] (some 4) 2).1 == [3, 4]
#guard (SubscriptionAction.close.applyOnException true mutedState).active == false
#guard (SubscriptionAction.close.applyOnException false mutedState).active == mutedState.active
#guard TerminationIndication.allUesTermination.movesAllSessionsBack
#guard !TerminationIndication.newUesTermination.movesAllSessionsBack

/-! ## Structured data types (clause 5.4.4) -/

def samplePlmn : PlmnId := { mcc := "262", mnc := "01" }
def sampleTai : Tai := { plmnId := samplePlmn, tac := "4305" }
def sampleEcgi : Ecgi := { plmnId := samplePlmn, eutraCellId := "5BD6007" }
def sampleNcgi : Ncgi := { plmnId := samplePlmn, nrCellId := "225BD6007" }
def sampleGnbId : GNbId := { bitLength := 30, gNBValue := "382A3F47" }
def sampleRanGnb : GlobalRanNodeId := { plmnId := samplePlmn, gNbId := some sampleGnbId }
def sampleRanNgenb : GlobalRanNodeId :=
  { plmnId := samplePlmn, ngeNbId := some "SMacroNGeNB-34B89" }

#guard (Snssai.ofKeyString? "255-19CDE0") == some { sst := 255, sd := some "19CDE0" }
#guard (Snssai.ofKeyString? "29") == some { sst := 29, sd := none }
#guard !isValidSnssaiKeyString "256"
#guard !isValidSnssaiKeyString "01"
#guard (PlmnId.ofKeyString? "262-01") == some { mcc := "262", mnc := "01" }
#guard (PlmnId.ofKeyString? "302-720") == some { mcc := "302", mnc := "720" }
#guard (PlmnIdNid.ofKeyString? "262-01-000007ed9d5") ==
  some { mcc := "262", mnc := "01", nid := some "000007ed9d5" }
#guard (PlmnIdNid.ofKeyString? "302-720-000007ed9d5").isSome
#guard PlmnIdNid.validForNetwork { mcc := "262", mnc := "01", nid := none } false
#guard !PlmnIdNid.validForNetwork { mcc := "262", mnc := "01", nid := none } true

#guard sampleGnbId.valid
#guard ({ bitLength := 22, gNBValue := "2A3F47" } : GNbId).valid
#guard GNbId.encode? 22 0x2A3F47 == some { bitLength := 22, gNBValue := "2A3F47" }
#guard !({ bitLength := 21, gNBValue := "2A3F47" } : GNbId).valid

#guard sampleRanGnb.validFor .gnb false
#guard !sampleRanGnb.validFor .gnb true
#guard !({ plmnId := samplePlmn, gNbId := some sampleGnbId, ngeNbId := some "SMacroNGeNB-34B89" }
  : GlobalRanNodeId).valid

def sampleEutraLoc : EutraLocation :=
  { tai := { plmnId := samplePlmn, tac := "0000" }
  , ignoreTai := some true
  , ecgi := sampleEcgi
  , globalNgenbId := some sampleRanNgenb }

#guard sampleEutraLoc.validForTaiAvailability false
#guard sampleEutraLoc.effectiveTai == none
#guard sampleEutraLoc.effectiveEcgi == some sampleEcgi

def sampleNtn : NtnTaiInfo :=
  { plmnId := { mcc := "262", mnc := "01" }, tacList := ["4305", "4306"], derivedTac := some "4305" }
def sampleNrLoc : NrLocation :=
  { tai := sampleTai, ncgi := sampleNcgi, globalGnbId := some sampleRanGnb, ntnTaiInfo := some sampleNtn }

#guard sampleNrLoc.valid
#guard sampleNrLoc.taiConsistentWithNtn
#guard sampleNrLoc.effectiveTai true == none
#guard sampleNrLoc.effectiveTai false == some sampleTai

def sampleN3ga : N3gaLocation :=
  { n3gppTai := some sampleTai
  , n3IwfId := some "5BD6"
  , ueIpv4Addr := some "192.0.2.1"
  , portNumber := some 4500
  , protocol := some .udp }

#guard sampleN3ga.validInContext { iface := .plmnInternal, scenario := .untrustedN3ga, natDetected := true }
#guard !sampleN3ga.validInContext { iface := .n5, scenario := .untrustedN3ga }

#guard ({ upIntegr := .required, upConfid := .notNeeded } : UpSecurity).allowsProtection true false
#guard !({ upIntegr := .required, upConfid := .notNeeded } : UpSecurity).allowsProtection true true

example : NgApCauseGroup.ofNat? NgApCauseGroup.nas.toNat = some .nas := by decide
#guard ({ group := 2, value := 10 } : NgApCause).valid
#guard !({ group := 5, value := 10 } : NgApCause).valid

def sampleGuami : Guami := { plmnId := { mcc := "262", mnc := "01" }, amfId := "020001" }
def sampleBackup : BackupAmfInfo := { backupAmf := "amf2.example.com", guamiList := none }
#guard sampleBackup.valid
#guard sampleBackup.servesGuami sampleGuami
#guard ({ sampleBackup with guamiList := some [sampleGuami] }).guamisOfPrimary [sampleGuami]
#guard !({ sampleBackup with guamiList := some [sampleGuami] }).guamisOfPrimary []

#guard ({ contentId := "part-1" } : RefToBinaryData).valid
#guard !({ contentId := "" } : RefToBinaryData).valid

#guard ({ tacs := some ["4305"] } : Area).valid
#guard ({ areaCode := some "A1" } : Area).valid
#guard !({ tacs := some ["4305"], areaCode := some "A1" } : Area).valid
#guard !({ tacs := some [] } : Area).valid

#guard ({ restrictionType := some .allowedAreas, areas := some [], maxNumOfTAs := some 5 }
  : ServiceAreaRestriction).valid
#guard !({ restrictionType := some .notAllowedAreas, areas := some [], maxNumOfTAs := some 5 }
  : ServiceAreaRestriction).valid
#guard !({ restrictionType := some .allowedAreas, areas := some [],
           maxNumOfTAsForNotAllowedAreas := some 5 } : ServiceAreaRestriction).valid

#guard isUeDedicatedPraId "123"
#guard isCnPredefinedPraId "11238660"
#guard !isUeDedicatedPraId "11238660"
#guard !isValidPraId "0123"
def samplePresence : PresenceInfo :=
  { praId := some "11238660", additionalPraId := some "123", presenceState := some .inArea }
#guard samplePresence.valid
#guard samplePresence.targetPraId == some "123"
#guard samplePresence.validForInterest .cnPredefinedPraSet

#guard ({ rttWithoutPmf := some true, mptcp := some true } : AtsssCapability).valid
#guard !({ rttWithoutPmf := some true } : AtsssCapability).valid

def sampleSmallData : SmallDataRateStatus :=
  { remainPacketsUl := some 10, validityTime := some "2026-12-19T23:37:34Z" }
#guard sampleSmallData.validFor
  { remainPacketsUlAvail := true, remainPacketsDlAvail := false, validityTimeAvail := true
  , remainExReportsUlAvail := false, remainExReportsDlAvail := false }

def sampleApnRate : ApnRateStatus :=
  { remainPacketsUl := some 5, remainPacketsDl := some 8 }
#guard sampleApnRate.validFor
  { remainPacketsUlAvail := true, remainPacketsDlAvail := true, validityTimeAvail := false
  , remainExReportsUlAvail := false, remainExReportsDlAvail := false }

#guard isValidOffloadPlmnId "262" "01"
#guard !isValidOffloadPlmnId "26" "01"
#guard isValidOffloadUniqueId "0A1B2C3D"
#guard parseOffloadVersion? "-v42".toList == some 42
#guard parseOffloadVersion? "-v100".toList == none
#guard parseOffloadVersion? "v42".toList == none
#guard ({ plmnId := { mcc := "262", mnc := "01" }, n3IwfId := some "5BD6" } :
  GlobalRanNodeId).n3IwfPresenceFor .n3iwf
#guard !({ plmnId := { mcc := "262", mnc := "01" } } :
  GlobalRanNodeId).nidRequiredForSnpn true
#guard ({ w5gbanLineType := some .pon } : N3gaLocation).lineTypeValid
#guard ({ remainPacketsUl := some 5 } : SmallDataRateStatus).remainPacketsUlValid
#guard !({ remainPacketsDl := some (-1) } : ApnRateStatus).remainPacketsDlValid

end FiveGLean.TS29571.SubscriptionTests
