/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29571.Subscription2

/-!
# TS 29.571 clauses 5.4.4.43–5.4.4.98 and 5.4.5: tests

Computable `#guard` and `example ... := by decide` checks covering the
structured data types, presence/cardinality predicates, context checks, and
enumeration string round trips of `FiveGLean/TS29571/Subscription2.lean`.
-/

namespace FiveGLean.TS29571.Subscription2Tests

open FiveGLean.TS29571
open FiveGLean.TS29571.Part2 FiveGLean.TS29571.Part2.Sub2Deps

/-! ## Dependency helpers and enumerations (`Sub2Deps`) -/

#guard isValidMcc "262"
#guard !isValidMcc "26"
#guard isValidMnc "01"
#guard isValidMnc "720"
#guard !isValidMnc "1"
#guard isValidTac "4305"
#guard isValidTac "63F84B"
#guard !isValidTac "430"
#guard isValidNid "000007ed9d5"
#guard !isValidNid "000007ed9d"
#guard isValidDnn "internet.mnc001.mcc262.gprs"
#guard !isValidDnn ""
#guard dnnEquiv "Internet.5GC" "internet.5gc"
#guard isValidCagId "00A17C01"
#guard !isValidCagId "00A17C0"
#guard isValidFiveQi 9
#guard !isValidFiveQi 256
#guard isValidBitRate "125 Mbps"
#guard isValidBitRate "0.125 Gbps"
#guard !isValidBitRate "125Mbps"
#guard !isValidBitRate "125 PBps"
#guard isValidOffloadIdentifier "262-01-00A17C01-v3"
#guard isValidOffloadIdentifier "302-720-00A17C01"
#guard !isValidOffloadIdentifier "262-01-00A17C01-v100"
#guard isValidSd "023400"
#guard isNoSdSentinel "FFFFFF"
#guard sdToNat? "000010" == some 16

#guard UeAuth.ofString? (UeAuth.toString .authorized) == some .authorized
#guard UeAuth.ofString? "NOT_AUTHORIZED" == some .notAuthorized
#guard UeAuth.ofString? "INVALID" == none
#guard AuthStatus.ofString? "EAP_SUCCESS" == some .eapSuccess
#guard AuthStatus.ofString? "PENDING" == some .pending
#guard BufferedNotificationsAction.ofString? "DROP_OLD" == some .dropOld
#guard SubscriptionAction.ofString? "CONTINUE_WITH_MUTING" == some .continueWithMuting
#guard SnssaiStatus.ofString? "UNAVAILABLE" == some .unavailable
#guard TerminationIndication.ofString? "ALL_UES_TERMINATION" == some .allUesTermination
#guard CagProvisionOperation.ofString? "REMOVE" == some .remove

/-! ## Clauses 5.4.4.43–5.4.4.51 -/

#guard ({} : BatteryIndication).valid
#guard ({ batteryInd := some true, replaceableInd := some false, rechargeableInd := some true } :
  BatteryIndication).valid
#guard !({ batteryInd := some false, replaceableInd := some true } : BatteryIndication).valid
#guard !({ rechargeableInd := some true } : BatteryIndication).valid
#guard ({} : BatteryIndication).isBatteryPowered == false
#guard ({ batteryInd := some true } : BatteryIndication).isBatteryPowered == true

#guard ({ acsUrl := some "https://acs.example.com/cwmp" } : AcsInfo).valid
#guard ({ acsIpv4Addr := some "192.0.2.10" } : AcsInfo).valid
#guard !({} : AcsInfo).valid
#guard !({ acsIpv4Addr := some "999.0.0.1" } : AcsInfo).valid

#guard ({ vehicleUeAuth := some .authorized } : NrV2xAuth).validInContext
  { vehicleUeAuthAvailable := true, pedestrianUeAuthAvailable := false }
#guard !({} : LteV2xAuth).validInContext
  { vehicleUeAuthAvailable := false, pedestrianUeAuthAvailable := true }

#guard (Pc5QoSPara.valid {
  pc5QosFlowList := [{
    pqi := 55
    pc5FlowBitRates := some { guaFbr := some "1 Mbps", maxFbr := some "2 Mbps" }
    range := some 500
  }]
  pc5LinkAmbr := some "10 Mbps"
})
#guard !({ pc5QosFlowList := [] } : Pc5QoSPara).valid
#guard !({ pqi := 300 } : Pc5QosFlowItem).valid

/-! ## Clauses 5.4.4.60–5.4.4.68 -/

#guard ({ snssai := { sst := 1, sd := some "010203" }, status := .eapSuccess } : NssaaStatus).valid
#guard !({ snssai := { sst := 256 }, status := .pending } : NssaaStatus).valid

#guard ({
  ssId := some "CorpWiFi"
  bssId := some "00-11-22-33-44-55"
  civicAddress := some "QUJD"
} : TnapId).validInContext
  { trustedWlanAccess := true, bssidAvailable := true,
    civicAddressAvailable := true, ueBehind5gRgTrustedWlan := false }
#guard !({ ssId := some "CorpWiFi" } : TnapId).validInContext
  { trustedWlanAccess := true, bssidAvailable := false,
    civicAddressAvailable := false, ueBehind5gRgTrustedWlan := true }

#guard ({ ssId := "TwapNet" } : TwapId).validInContext
  { bssidAvailable := false, civicAddressAvailable := false }
#guard !({ ssId := "" } : TwapId).valid

#guard ({ start := "023400", endSd := "023499" } : SdRange).valid
#guard ({ start := "023400", endSd := "023499" } : SdRange).ordered
#guard ({ start := "023400", endSd := "023499" } : SdRange).containsSd "023450"
#guard !({ start := "023400", endSd := "023499" } : SdRange).containsSd "023500"

#guard ({ sdRanges := some [{ start := "023400", endSd := "023499" }] } : SnssaiExtension).valid
#guard ({ wildcardSd := some true } : SnssaiExtension).valid
#guard !({ wildcardSd := some false } : SnssaiExtension).valid
#guard !({ sdRanges := some [{ start := "023400", endSd := "023499" }],
           wildcardSd := some true } : SnssaiExtension).valid
#guard ({ wildcardSd := some true } : SnssaiExtension).supportsSd "FFFFFF"

example : ({ proseDirectDiscoveryAuth := some .authorized } : ProseServiceAuth).validInContext
    { proseDirectDiscoveryAuthAvailable := true
      proseDirectCommunicationAuthAvailable := false
      proseL2RelayAuthAvailable := false
      proseL3RelayAuthAvailable := false
      proseL2RemoteAuthAvailable := false
      proseL3RemoteAuthAvailable := false
      proseMultipathComL2RemoteAuthAvailable := false
      proseL2UeRelayAuthAvailable := false
      proseL3UeRelayAuthAvailable := false
      proseL2EndAuthAvailable := false
      proseL3EndAuthAvailable := false
      proseL3IntermediateRelayAuthAvailable := false
      proseL3RemoteMultihopAuthAvailable := false
      proseL3RelayMultihopAuthAvailable := false
      proseL3UeRelayMultihopAuthAvailable := false
      proseL3EndMultihopAuthAvailable := false
      proseL2IntermediateRelayAuthAvailable := false
      proseL2RemoteMultihopAuthAvailable := false
      proseL2RelayMultihopAuthAvailable := false } = true := by decide

/-! ## Clauses 5.4.4.69–5.4.4.79 -/

#guard ({ ipv4Addr := some "192.0.2.1" } : IpAddr).valid
#guard ({ ipv6Addr := some "2001:db8::1" } : IpAddr).valid
#guard ({ ipv6Prefix := some "2001:db8::/32" } : IpAddr).valid
#guard !({} : IpAddr).valid
#guard !({ ipv4Addr := some "192.0.2.1", ipv6Addr := some "2001:db8::1" } : IpAddr).valid

#guard ({
  ecsFqdnList := some ["ecs.example.com"]
  ecsIpAddressList := some [{ ipv4Addr := some "192.0.2.5" }]
  ecsUriList := some ["https://ecs.example.com"]
  ecsProviderId := some "prov-1"
} : EcsServerAddr).valid
#guard !({ ecsFqdnList := some [] } : EcsServerAddr).valid

#guard ({ numericValNumUes := some 100, percValueNumUes := some 50,
          uesWithPduSessionInd := some true } : SACInfo).validInContext
  { usage := .reportStatus }
#guard !({ percValueNumUes := some 101 } : SACInfo).valid
#guard !({ uesWithPduSessionInd := some true, numericValNumPduSess := some 10 } :
  SACInfo).validInContext { usage := .reportStatus }
#guard !({} : SACInfo).validInContext
  { usage := .reportThreshold, uesThresholdWasNumeric := true }
#guard ({} : SACInfo).reportsUesWithPduSession == false

#guard ({ trackingAreaList := some [{ plmnId := { mcc := "262", mnc := "01" }, tac := "0001" }],
          countries := some ["262"] } : SpatialValidityCond).valid
#guard ({ callbackUri := "https://pcf.example.com/cb", bindingInfo := some "bl=1" } :
  PcfUeCallbackInfo).validInContext true

#guard ({ snssai := { sst := 1 }, dnn := "REPLACED.5GC" } : PduSessionInfo).matchesContext
  { originalDnn := "orig.5gc", replacedDnn := some "replaced.5gc" }
#guard !({ snssai := { sst := 1 }, dnn := "orig.5gc" } : PduSessionInfo).matchesContext
  { originalDnn := "orig.5gc", replacedDnn := some "replaced.5gc" }

#guard ({ source := { ip := { ipv4Addr := some "192.0.2.1" }, port := 8080 },
          target := { ip := { ipv6Addr := some "2001:db8::2" }, port := 8443 } } :
  EasIpReplacementInfo).valid

/-! ## Clauses 5.4.4.83–5.4.4.98 and 5.4.5 -/

#guard ({ bufferedNotifs := some .dropOld, subscription := some .close } :
  MutingExceptionInstructions).bufferedNotifs == some .dropOld
#guard ({ maxNoOfNotif := some 5, durationBufferedNotif := some 30 } :
  MutingNotificationsSettings).shouldApplyBufferedAction 6 0 == true
#guard ({ maxNoOfNotif := some 5, durationBufferedNotif := some 30 } :
  MutingNotificationsSettings).shouldApplyBufferedAction 5 31 == true
#guard ({ maxNoOfNotif := some 5, durationBufferedNotif := some 30 } :
  MutingNotificationsSettings).shouldApplyBufferedAction 5 30 == false
#guard ({ maxNoOfNotif := some 5, durationBufferedNotif := some 30 } :
  MutingNotificationsSettings).shouldApplyBufferedAction 5 10 == false

#guard ({} : VplmnOffloadingInfo).valid
#guard ({} : VplmnOffloadingInfo).isAllowedTraffic == true
#guard !({ allowedTraffic := some false } : VplmnOffloadingInfo).valid
#guard ({ allowedTraffic := some false, fqdnList := some ["blocked.example.com"] } :
  VplmnOffloadingInfo).valid
#guard ({} : VplmnOffloadingInfo).resolveVplmnId { mcc := "262", mnc := "01" } ==
  { mcc := "262", mnc := "01" }

#guard ({ snssai := { sst := 1 },
          allowedTaiList := [{ plmnId := { mcc := "262", mnc := "01" }, tac := "0001" }] } :
  PartiallyAllowedSnssai).valid
#guard !({ snssai := { sst := 1 }, allowedTaiList := [] } : PartiallyAllowedSnssai).valid

#guard VarRepPeriod.selectRepPeriod
  [{ repPeriod := 60, percValueNfLoad := some 10 },
   { repPeriod := 30, percValueNfLoad := some 50 },
   { repPeriod := 10, percValueNfLoad := some 80 }] 65 == some 30

#guard ({ rgSlPosPc5Auth := some .authorized, rgSlPosServerAuth := some .notAuthorized } :
  RangingSlPosAuth).validInContext
  { rgSlPosPc5AuthAvailable := true, rgSlPosLocAuthAvailable := false,
    rgSlPosClientAuthAvailable := false, rgSlPosServerAuthAvailable := true }
#guard ({ uavUeAuth := some .authorized } : NrA2xAuth).validInContext true
#guard !({} : LteA2xAuth).validInContext true

#guard ({ sNssai := { sst := 1 }, deregInactTimer := some 120 } : SliceUsageControlInfo).valid
#guard !({ sNssai := { sst := 1 } } : SliceUsageControlInfo).valid

#guard ({ plmnId := { mcc := "262", mnc := "01" }, tacList := ["0001", "0002"],
          derivedTac := some "0003" } : NtnTaiInfo).validInContext true
#guard !({ plmnId := { mcc := "262", mnc := "01" }, tacList := ["0001"],
           derivedTac := some "0003" } : NtnTaiInfo).validInContext false

#guard ({ percValueNumUes := some 25 } : MitigationInfo).valid
#guard ({ newUesInd := some true } : MitigationInfo).valid
#guard !({ newUesInd := some false } : MitigationInfo).valid
#guard !({} : MitigationInfo).valid

#guard ({ offloadIdentifier := some "262-01-00A17C01" } :
  LocalOffloadingManagementInfo).usesStoredPolicy == true
#guard !({} : LocalOffloadingManagementInfo).valid

#guard ({ cagInfo := ["00A17C01"], commonValidTimePeriodList := some [] } :
  CagProvisionInformation).valid
#guard !({ cagInfo := ["00A17C01"] } : CagProvisionInformation).valid
#guard ({ cagInfo := ["00A17C01"], provisionOperation := some .remove } :
  CagProvisionInformation).valid
#guard ({ cagInfo := ["00A17C01"], commonValidTimePeriodList := some [] } :
  CagProvisionInformation).isPermanentlyAllowed "00A17C01" == true

#guard ({ snssai := { sst := 1, sd := some "023450" },
          extension := { sdRanges := some [{ start := "023400", endSd := "023499" }] } } :
  ExtSnssai).valid
#guard !({ snssai := { sst := 1, sd := some "023500" },
           extension := { sdRanges := some [{ start := "023400", endSd := "023499" }] } } :
  ExtSnssai).valid
#guard !({ snssai := { sst := 1 },
           extension := { wildcardSd := some true } } : ExtSnssai).valid

#guard ({
  snssai := { sst := 1 }
  status := some .unavailable
  altSnssai := some { sst := 2 }
  plmnId := some { mcc := "262", mnc := "01" }
} : SnssaiReplaceInfo).validInContext
  { statusChanged := true, altSnssaiRequested := true, isTerminationNotif := false,
    isRoaming := true, impactedIsHplmn := true, isReplacementNotif := true }
#guard ({ snssai := { sst := 1 } } : SnssaiReplaceInfo).appliesToAllUes == true
#guard ({ snssai := { sst := 1 }, mitigationInfo := some { newUesInd := some true } } :
  SnssaiReplaceInfo).appliesToAllUes == false

#guard ({ proseDirectDiscoveryAuth := some .authorized } : ProseServiceAuth).isDirectDiscoveryAuthorized
#guard !({ proseL2RelayAuth := some .notAuthorized } : ProseServiceAuth).isL2RelayAuthorized
#guard ({ numericValNumUes := some 10 } : SACInfo).numUesValid
#guard !({ percValueNumPduSess := some 101 } : SACInfo).percPduSessValid
#guard ({ snssai := { sst := 1 }, mitigationInfo := some { newUesInd := some true } } :
  SnssaiReplaceInfo).mitigationInfoContextOk
  { statusChanged := false, altSnssaiRequested := false, isTerminationNotif := false,
    isRoaming := false, impactedIsHplmn := false, isReplacementNotif := true }
#guard !({ snssai := { sst := 1 }, mitigationInfo := some { newUesInd := some true } } :
  SnssaiReplaceInfo).mitigationInfoContextOk
  { statusChanged := false, altSnssaiRequested := false, isTerminationNotif := false,
    isRoaming := false, impactedIsHplmn := false, isReplacementNotif := false }

end FiveGLean.TS29571.Subscription2Tests
