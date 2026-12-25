/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23502.PduEstablishment

/-! Executable checks for the TS 23.502 PDU Session Establishment model. -/
namespace FiveGLean.TS23502

open FiveGLean.TS23501

private def tSlice : PduEstSNssai := ⟨1, some 0⟩
private def tSliceAlt : PduEstSNssai := ⟨1, some 1⟩
private def tHplmnSlice : PduEstSNssai := ⟨2, some 0⟩
private def tDnn : PduEstDnn := "internet"

private def tUe : PduEstUeContext :=
  { rm := ⟨.registered, .deregistered⟩
    cm := ⟨.idle, .idle⟩
    micoActive := true
    allowedNssai := [tSlice]
    altMappings := [⟨tSlice, tSliceAlt⟩]
    mappingOfAllowed := [⟨tSlice, tHplmnSlice⟩]
    ladnDnns := ["ladn1"]
    inLadnArea := []
    sliceLocationValidity := [(tSlice, true)]
    ciotHcNegotiated := true
    integrityMaxDataRate := 100
    supportsPmContainer := true
    dsTtMacAddress := some 0x112233445566
    ueDsttResidenceTime := some 42
    hostsEec := true
    hostsEdc := true }

private def tAmf : PduEstAmfContext :=
  { supi := some "imsi-001010000000001"
    gpsi := some "msisdn-33600000001"
    rm := ⟨.registered, .deregistered⟩
    cm := ⟨.idle, .idle⟩
    micoActive := true
    allowedNssai := [tSlice]
    sliceMappings := [⟨tSlice, tHplmnSlice⟩]
    subscribedDnns := [(tHplmnSlice, [tDnn])]
    defaultDnns := [(tHplmnSlice, tDnn)]
    networkSupportedDnns := [tDnn]
    smfCandidates := ["smf-1", "smf-2"]
    ceModeB := true
    ceModeBRestricted := false }

private def tSub : PduEstSubData :=
  { allowedSNssais := [tHplmnSlice]
    allowedDnns := [tDnn]
    allowedPduTypes := [.ipv4, .ipv6, .ethernet]
    sscSub := ⟨[.m1, .m2], .m1⟩ }

private def tSmfCfg : PduEstSmfConfig :=
  { upfCatalog :=
      [ { upfId := "upf-basic" },
        { upfId := "upf-moq", supportsMoqRelay := true } ] }

-- Clause 4.3.2.1: Device trigger and ATSSS access mode
#guard pduEstTriggerUe { targetAppId := "app.ims" } ["app.ims"] ==
  some (.networkTriggered, "app.ims")
#guard pduEstTriggerUe { targetAppId := "app.other" } ["app.ims"] == none
#guard pduEstAccessModeAllowed false (.multiAccess true true) == false
#guard pduEstAccessModeAllowed true (.multiAccess true true) == true
#guard pduEstAccessModeAllowed false (.singleAccess .threeGpp) == true

-- Step 1: UE blocks LADN outside area, allows emergency, attaches alt/hplmn S-NSSAI and HC
#guard pduEstBuildUeRequest tUe
  { pduId := 1, access := .threeGpp, requestType := .initialRequest,
    dnn := some "ladn1", snssai := some tSlice } == none

#guard match pduEstBuildUeRequest tUe
  { pduId := 1, access := .threeGpp, requestType := .initialRequest,
    dnn := some tDnn, snssai := some tSlice, pduType := .ethernet,
    hcCfg := some { profile := 1 } } with
  | some req =>
    req.altSNssai == some tSliceAlt &&
    req.hplmnSNssai == some tHplmnSlice &&
    req.hcCfg == some { profile := 1 } &&
    req.dsTtMacAddress == some 0x112233445566 &&
    req.ueDsttResidenceTime == some 42 &&
    req.pco.ecsAddressViaNas && req.pco.edcSupported
  | none => false

-- Unstructured omits header compression config
#guard match pduEstBuildUeRequest tUe
  { pduId := 2, access := .threeGpp, requestType := .initialRequest,
    dnn := some tDnn, snssai := some tSlice, pduType := .unstructured,
    hcCfg := some { profile := 1 } } with
  | some req => req.hcCfg == none
  | none => false

-- MICO deactivation on emergency request
#guard (pduEstUeDeactivateMico tUe .emergencyRequest).micoActive == false

-- Step 2-3: AMF single-slice selection, emergency-registered reject, and CE mode B timer flag
#guard match pduEstAmfHandleRequest tAmf
  { nasRequest := { pduId := 5, requestType := .initialRequest, dnn := some tDnn },
    userLocationInfo := some 99, accessType := some .threeGpp } with
  | .proceed n11 _ =>
    n11.slices.serving == tSlice &&
    n11.selectedDnn == tDnn &&
    n11.smfId == "smf-1" &&
    n11.extendedNasSmTimer &&
    n11.gpsi == some "msisdn-33600000001"
  | _ => false

#guard match pduEstAmfHandleRequest { tAmf with emergencyRegistered := true }
  { nasRequest := { pduId := 6, requestType := .initialRequest, dnn := some tDnn },
    userLocationInfo := none, accessType := some .threeGpp } with
  | .reject .emergencyOnly _ => true
  | _ => false

-- DNN replacement policy
#guard match pduEstResolveDnn { tAmf with pcfReplaceDnn := [(tDnn, "corp")] } tSlice
  { pduId := 7, requestType := .initialRequest, dnn := some tDnn } with
  | .replaceViaPcf "internet" "corp" => true
  | _ => false

-- SMF discovery: vNRF preserves AMF ID
#guard (pduEstHrVnrfForward "hnrf-1"
  { amfId := "amf-42", snssai := tHplmnSlice, supiPlmn := "00101",
    servingPlmn := "00202", dnn := tDnn }).amfId == "amf-42"

-- Multiple PDU sessions: same-SMF flag
#guard pduEstSelectSmf true (some "smf-existing") ["smf-1", "smf-2"] == some "smf-existing"
#guard pduEstSelectSmf false (some "smf-existing") ["smf-1", "smf-2"] == some "smf-1"

-- SMF creation: selects MoQ UPF when PCC rule requests MoQ, accepts allowed SSC/type
private def tN11 : PduEstN11Request :=
  { isUpdate := false, smfId := "smf-1", pduId := 10, supi := some "imsi-1",
    supiAuthenticated := true, pei := "pei-1", gpsi := none, selectedDnn := tDnn,
    ueRequestedDnn := some tDnn, dnnSelectionMode := .verified,
    slices := { serving := tSlice, hplmn := some tHplmnSlice },
    sliceAreaRestriction := false, requestType := .initialRequest, oldPduSessionId := none,
    access := .threeGpp, ratType := .nr, pcfId := some "pcf-1", samePcfIndication := false,
    ueInLadnArea := none, cpCiotIndication := false, cpOnlyIndicator := false,
    extendedNasSmTimer := false, satBackhaul := .none, geoSatelliteId := none,
    disasterRoaming := false,
    ueReq := { pduId := 10, requestType := .initialRequest, dnn := some tDnn,
               pduType := .ipv4, requestedSscMode := some .m2, alwaysOnRequested := true } }

#guard match pduEstSmfCreateSession tSmfCfg .nonRoaming tSub tN11 false
  [{ qfi := 1, moqRequested := true }] 777 (some "10.0.0.1") [] false false false none with
  | .accepted ctx tr n4 _ =>
    ctx.selectedUpf == some "upf-moq" &&
    ctx.selectedSscMode == .m2 &&
    ctx.alwaysOn &&
    tr.n2.isSome &&
    n4.isSome
  | _ => false

-- SMF rejection omits N2 container
#guard match pduEstSmfCreateSession tSmfCfg .nonRoaming tSub
  { tN11 with ueReq := { tN11.ueReq with pduType := .unstructured } }
  false [{ qfi := 1 }] 777 none [] false false false none with
  | .rejected .pduTypeNotAllowed tr none => tr.n2 == none
  | _ => false

-- The subscribed User Plane Security Policy takes precedence over the local configuration
#guard match pduEstSmfCreateSession tSmfCfg .nonRoaming
  { tSub with upSecurityPolicy := some .notNeeded } tN11 false
  [{ qfi := 1 }] 777 (some "10.0.0.1") [] false false false none with
  | .accepted _ tr _ _ => tr.n2.map (·.upSecurityPolicy) == some .notNeeded
  | _ => false

-- Failure cleanup releases every allocated resource
private def tActiveCtx : PduEstSmContext :=
  { pduId := 10, supi := some "imsi-1", servingSNssai := tSlice, hplmnSNssai := tHplmnSlice,
    dnn := tDnn, selectedPduType := .ipv4, selectedSscMode := .m1, pcfId := some "pcf-1",
    selectedUpf := some "upf-1", n4SessionActive := true, allocatedIp := some "10.0.0.1",
    udmSubscribed := true, udmRegistered := true, qosProfiles := [{ qfi := 1 }] }

-- An existing PDU session keeps its address, SSC mode and anchor; without a stored context
-- the request is rejected
private def tExisting : PduEstN11Request := { tN11 with requestType := .existingPduSession }

#guard match pduEstSmfCreateSession tSmfCfg .nonRoaming tSub tExisting true
  [{ qfi := 1 }] 777 (some "10.0.0.2") [] false false false none (some tActiveCtx) with
  | .accepted ctx _ _ _ =>
    ctx.allocatedIp == some "10.0.0.1" && ctx.selectedSscMode == .m1 &&
    ctx.selectedUpf == some "upf-1" && !ctx.secondaryAuthPerformed
  | _ => false

#guard match pduEstSmfCreateSession tSmfCfg .nonRoaming tSub tExisting false
  [{ qfi := 1 }] 777 (some "10.0.0.2") [] false false false none with
  | .rejected .existingSessionNotFound _ _ => true
  | _ => false

#guard match pduEstSmfCleanupOnFailure tActiveCtx
  { sessions := [10], cnTunnelMap := [(10, 777)] }
  { sdmSubscriptions := [("imsi-1", tDnn, tHplmnSlice)] } with
  | (c, u, d) =>
    c.released && !c.n4SessionActive && c.allocatedIp == none && c.pcfId == none &&
    u.sessions == [] && d.sdmSubscriptions == []

-- UPF flushes buffered DL packets on N4 modification
#guard match pduEstUpfModifyAndFlush
  { bufferedDlPackets := [(10, 100), (20, 200)] } 10 888 with
  | u => u.deliveredDlPackets == [(10, 100)] && u.bufferedDlPackets == [(20, 200)]

-- (R)AN forwards NAS only with resource additions
private def tN2Sample : PduEstN2SmInfo :=
  { pduId := 10, cnTunnelInfo := 777, qosProfiles := [{ qfi := 1 }],
    servingSNssai := tSlice, dnn := tDnn }

#guard (pduEstRanHandleN2 (some tN2Sample) none false none [] false).nasForwardedToUe == false

-- Home-routed always-on requires both H-SMF and V-SMF approval
#guard (pduEstHrVsmfApply
  (pduEstHrHsmfCreate true true false true true false none [1, 2] true)
  [1] false).alwaysOnGranted == false
#guard (pduEstHrVsmfApply
  (pduEstHrHsmfCreate true true false true true false none [1, 2] true)
  [1] true).alwaysOnGranted == true
-- The H-SMF may require an always-on session that the UE did not request.
#guard (pduEstHrVsmfApply
  (pduEstHrHsmfCreate false true true true true false none [1, 2] true)
  [1] true).alwaysOnGranted == true

-- Kernel-checked theorem smoke tests
example (hNrf : PduEstNfId) (req : PduEstNfDiscoveryReq) :
    (pduEstHrVnrfForward hNrf req).amfId = req.amfId :=
  pduEst_hr_vnrf_preserves_amf_id hNrf req

example (reqType : PduEstRequestType) (dnAuth : Bool) (h : reqType.isEmergency = true) :
    pduEstSmfShouldSecondaryAuth reqType dnAuth = false :=
  pduEst_emergency_no_secondary_auth reqType dnAuth h

#guard PduEstProcedureKind.networkTriggered.isNetworkTriggered == true
#guard PduEstProcedureKind.ueInitiated.isNetworkTriggered == false
#guard pduEstAmfNbIotDecision { tAmf with ratType := .nbIot, nbIotActiveUpSessions := 1, nbIotMaxUpSessions := 1 } ==
  .continueCpCiot
#guard pduEstAmfNbIotDecision { tAmf with ratType := .nbIot, nbIotActiveUpSessions := 0, nbIotMaxUpSessions := 0 } ==
  .continueCpOnly
#guard pduEstSmfAcceptsDnnMode .verified false == true
#guard pduEstSmfAcceptsDnnMode .netProvidedNotVerified false == false
#guard pduEstPcfBridgeRouterArmed { tsnBridgeRouterTrigger := true } true == true
#guard pduEstPcfDetNetMtu true (some 1400) == some 1400

/-! An unfulfilled "Preferred" user plane security policy does not stop the resource setup. -/

#guard (pduEstRanHandleN2 (some { tN2Sample with upSecurityPolicy := .preferred })
  none true none [] true).nasForwardedToUe == true
#guard (pduEstRanHandleN2 (some { tN2Sample with upSecurityPolicy := .required })
  none true none [] true).nasForwardedToUe == false

/-! Checks for the builders of clause 4.3.2.2. -/

#guard pduEstDeviceTriggerSent .networkTriggered { targetAppId := "a" } != none
#guard pduEstDeviceTriggerSent .ueInitiated { targetAppId := "a" } == none
#guard (pduEstUeStoreAndLimit tUe (some 3) 3).2 == false
#guard (pduEstUeStoreAndLimit tUe (some 3) 2).2 == true
#guard pduEstAmfNssfRequest [tSlice] tSlice "00101" 1 .homeRouted == none
#guard pduEstAmfNssfStep true [tSlice] tSlice "00101" 1 .nonRoaming == none
#guard (pduEstAmfNssfStep false [tSlice] tSlice "00101" 1 .nonRoaming).isSome
#guard (pduEstNssfSelect [(tSlice, "nrf-1", none)]
  { servingSNssai := tSlice, supiPlmn := "00101", tai := 1, roamMode := .nonRoaming }) ==
  some { nrfId := "nrf-1" }
#guard (pduEstAmfNfDiscoveryReq "amf" tSlice "00101" "00101" tDnn [(tSlice, "nsi-1")]).nsiId ==
  some "nsi-1"
#guard pduEstAmfCheckMovedSession [tSlice] tSlice "v" "v" "h" == none
#guard pduEstAmfCheckMovedSession [tSlice] tSlice "x" "v" "h" == some .smfSelectionFailed
#guard pduEstAmfCheckMovedSession [] tSlice "v" "v" "h" == some .smfSelectionFailed
#guard match pduEstAmfHandleMovedRequest tAmf
  { nasRequest := { pduId := 5, requestType := .existingPduSession, dnn := some tDnn },
    userLocationInfo := none, accessType := some .threeGpp } true tSlice "x" "v" "h" with
  | .reject .smfSelectionFailed _ => true
  | _ => false
#guard pduEstSmfRanQosRequest .threeGpp true true true == .l4sEcnInRan
#guard pduEstSmfRanQosRequest .nonThreeGpp true true true == .none
#guard pduEstSmfNon3gppQosRequest .nonThreeGpp true == .l4sEcnInNon3gpp
#guard pduEstSmfDeriveEcsInfo true .nonRoaming none none (some "loc") == some "loc"
#guard pduEstSmfDeriveEcsInfo true .localBreakout none none (some "loc") == none
#guard pduEstSmfNasSmTimer true 1 2 == 2
#guard pduEstSmfRedundancyRejected { rsn := some 1 } true false false == true
#guard pduEstHrDisasterPolicyApplies false true == false
#guard pduEstHrAmfAfterLboRefusal true true "v1" ["v1", "v2"] ==
  some { roamMode := .homeRouted, vSmf := "v2" }
#guard pduEstHrAmfAfterLboRefusal true false "v1" ["v1", "v2"] ==
  some { roamMode := .homeRouted, vSmf := "v1" }

-- Redundancy that is accepted without redundancy handling is not passed to the (R)AN
#guard match pduEstSmfCreateSession tSmfCfg .nonRoaming { tSub with redundancyAllowed := false }
  { tN11 with ueReq := { tN11.ueReq with redundancy := { pairId := some 1, rsn := some 1 } } }
  false [{ qfi := 1 }] 777 none [] false false false none with
  | .accepted _ tr _ _ =>
    match tr.n2 with
    | some info => info.redundancy == {} && info.qosProfiles.all (!·.redundantTransmission)
    | none => false
  | _ => false

-- A slice marked not valid at the location is not triggered, one without information is.
#guard !pduEstUeCanTrigger { tUe with sliceLocationValidity := [(tSlice, false)] }
  none (some tSlice)
#guard pduEstUeCanTrigger { tUe with sliceLocationValidity := [] } none (some tSlice)

private def tPcfReq : PduEstPcfReq := { pcfId := "pcf", snssai := tSlice, dnn := tDnn }

-- No PS Data Off status from the UE: none is forwarded.
#guard ({} : PduEstPcoUe).psDataOff == none

-- The UDM need not query the UDR nor subscribe there.
#guard (pduEstUdmGetSmData {} "imsi" tDnn tSlice "20801" true false false).udrQueried == []
#guard (pduEstUdmGetSmData {} "imsi" tDnn tSlice "20801" true true false).udrSubscriptions == []

-- ON-SNPN information is added to the request only in an ON-SNPN.
#guard (pduEstPcfReqOnSnpn true tPcfReq (some "msisdn") ["pvs"] true).onboardingIndication
#guard pduEstPcfReqOnSnpn false tPcfReq (some "msisdn") ["pvs"] true == tPcfReq

-- The PCF may notify or not.
#guard pduEstPcfUrspNotify { tPcfReq with urspReport := some {} } false == none

-- The AMF may provide the Disaster Roaming service indication or not.
#guard (pduEstAmfMayProvideDisasterRoaming { tAmf with disasterRoaming := true } true tN11).disasterRoaming
#guard !(pduEstAmfMayProvideDisasterRoaming { tAmf with disasterRoaming := true } false tN11).disasterRoaming

-- The SMF may modify the SM Policy Association or not, and only reports the triggers that were set.
#guard pduEstSmfPolicyModification true [.ueIpAllocated] [.ueIpAllocated, .urspConnectionCapabilities]
  == some { metTriggers := [.ueIpAllocated] }
#guard pduEstSmfPolicyModification false [.ueIpAllocated] [.ueIpAllocated] == none

-- L4S marking and the Event Exposure information are added to the N4 request only when they apply.
#guard (pduEstSmfN4L4sRequest true [1] { pduId := 1 }).l4sEcnMarkingQfis == [1]
#guard pduEstSmfN4L4sRequest false [1] { pduId := 1 } == { pduId := 1 }
#guard (pduEstSmfN4EventExposureRequest { upfId := "upf", supportsEventExposure := true } tDnn tSlice
  { pduId := 1 }).snssai == some tSlice
#guard pduEstSmfN4EventExposureRequest { upfId := "upf" } tDnn tSlice { pduId := 1 } == { pduId := 1 }

-- The DNN and S-NSSAI for the user-plane Node ID, and the UL Protocol Descriptions, are optional.
#guard (pduEstSmfN4NodeIdInfo true tDnn tSlice { pduId := 1 }).dnn == some tDnn
#guard pduEstSmfN4NodeIdInfo false tDnn tSlice { pduId := 1 } == { pduId := 1 }
#guard pduEstN1MayProvideUlDescs false [] == []

-- The AMF forwards what the SMF transferred.
#guard (pduEstAmfForwardToRan { pduId := 1, n1 := .reject .emergencyOnly, n2 := none }).nasToUe ==
  .reject .emergencyOnly

-- The CN Tunnel Info of a session lists the core network addresses of its own N3 tunnels.
#guard pduEstCnTunnelAddresses [⟨1, "10.0.0.1"⟩, ⟨2, "10.0.0.2"⟩] 1 == ["10.0.0.1"]

-- Without an accepted configuration no context is established.
#guard pduEstSmfHcContext true false true none == none

-- The reject of step 17 is sent only on a failure of the user plane resources.
private def tRanFailed : PduEstRanResponse :=
  { nasForwardedToUe := false
    resourceAdditionsIncluded := false
    upSetupFailed := true }

private def tRanOk : PduEstRanResponse :=
  { nasForwardedToUe := true
    resourceAdditionsIncluded := true }

#guard pduEstSmfUpdateSmContextReject tRanFailed .preferred ==
  some { n1 := .reject .upResourceSetupFailed }
#guard pduEstSmfUpdateSmContextReject tRanOk .required == none

-- The UDM may store in the UDR, and the SMF may modify the policy association, or not.
private def tUdmReg : PduEstUdmReg :=
  { supi := "imsi"
    pduId := 1
    smfId := "smf"
    dnn := tDnn
    snssai := tSlice
    emergency := false }

#guard pduEstUdmMayStoreInUdr false [] tUdmReg == []
#guard pduEstUdmMayStoreInUdr true [] tUdmReg == [tUdmReg]
#guard pduEstSmfBridgeModification true false == none
#guard pduEstSmfBridgeModification true true ==
  some { metTriggers := [.bridgeRouterInfoAvailable] }

-- The alternative H-SMFs are those that the NRF returned besides the selected one.
#guard (pduEstHrHSmfSelection ["h1", "h2"]).map (·.alternativeHSmfs) == some ["h2"]

-- The V-SMF may provide N4 rules, and the UDM may update the UDR, or not.
#guard pduEstHrVsmfProvideUlRules false 1 0 == none
#guard (pduEstHrVsmfProvideDlRules true 1 0).isSome
#guard pduEstUdmMayRemoveFromUdr false [tUdmReg] "imsi" tDnn 1 == [tUdmReg]
#guard pduEstUdmMayRemoveFromUdr true [tUdmReg] "imsi" tDnn 1 == []

-- The hNRF may execute 3(B) although it holds profiles.
#guard pduEstHNrfExecute (some "nrf2") ["smf1"] ["smf2"] none == .delegated "nrf2" ["smf2"] none

-- A second PDU Session with the same DNN and S-NSSAI may use the same SMF or another one.
private def tSess1 : PduEstSessionSmf := { pduId := 1, dnn := tDnn, snssai := tSlice, smf := "s1" }

#guard (pduEstAmfAddSession [tSess1] { tSess1 with pduId := 2 } ["s1", "s2"]).isSome
#guard (pduEstAmfAddSession [tSess1] { tSess1 with pduId := 2, smf := "s2" } ["s1", "s2"]).isSome
#guard pduEstAmfAddSession [tSess1] tSess1 ["s1"] == none

end FiveGLean.TS23502
