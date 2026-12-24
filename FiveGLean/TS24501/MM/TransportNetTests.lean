/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.TransportNetProofs

/-!
# Executable tests of the network-initiated NAS transport model
-/

namespace FiveGLean.TS24501.MM.Transport.NetTests

open FiveGLean.Core FiveGLean.TS24501.IE FiveGLean.TS24501.IE.Mm2 FiveGLean.TS24501.IE.Common2
  FiveGLean.TS24501.MM FiveGLean.TS24501.MM.Transport FiveGLean.TS24501.MM.Transport.Ue

def psi5 : PduSessionIdentity2 := ⟨5⟩
def env : DlEnv := {}
def bo : BackoffTimer := ⟨0x21⟩

def ulN1 : UlNasTransport :=
  { payloadType := .n1SmInformation, payload := plainContainer [0xC1, 0xFF],
    info := { psi := some psi5 } }

def ulCiot : UlNasTransport :=
  { payloadType := .ciotUserData, payload := plainContainer [7], info := { psi := some psi5 } }

def ulUpp : UlNasTransport :=
  { payloadType := .uppCmi, payload := plainContainer [9], additionalInfo := some [1] }

/-! ## AMF -/

#guard (env.build (.n1Sm [1] psi5 false)).map (·.psi) = some (some psi5)
#guard (({ env with connected := false }).build (.n1Sm [1] psi5 true)).isNone
#guard (({ env with connected := false }).build (.n1Sm [1] psi5 false)).isSome
#guard (env.build (.sms [1])).map (·.payloadType) = some .sms
#guard (env.build (.lpp [1] [2])).map (·.additionalInfo) = some (some [2])
#guard (env.build (.slpp [1] [2])).map (·.payloadType) = some .slpp
#guard (env.build (.sor [1])).map (·.payloadType) = some .sorTransparent
#guard (env.build (.lcsApp [1])).map (·.additionalInfo) = some none
#guard (env.build (.lcsLmf [1] [3])).map (·.additionalInfo) = some (some [3])
#guard (env.build (.ciot [1] psi5)).map (·.psi) = some (some psi5)
#guard (env.build (.eventNotification [.srvccHandoverCancelled])).map (·.payloadType) = some .eventNotification
#guard (({ env with ueEventNotification := false }).build (.eventNotification [])).isNone
#guard env.resendAccess .threeGpp = some .nonThreeGpp
#guard ({ env with resendSms := false }).resendAccess .nonThreeGpp = none
#guard ({ env with registeredBoth := false }).resendAccess .threeGpp = none

-- cases e) to m3
#guard (env.build (.notForwarded (.routing false) ulN1 none)).map (·.cause) = some (some cause90)
#guard (env.build (.notForwarded (.routing true) ulN1 (some bo))).map (·.backoff) = some (some bo)
#guard (env.build (.notForwarded (.routing false) ulN1 (some bo))).map (·.backoff) = some none
#guard (env.build (.notForwarded (.congestion .dnn) ulN1 none)).isNone
#guard (env.build (.notForwarded (.congestion .dnn) ulN1 (some bo))).map (·.cause) = some (some cause22)
#guard (env.build (.notForwarded (.congestion .t3447) ulN1 none)).map (·.cause) = some (some cause22)
#guard (env.build (.notForwarded (.congestion .snssaiDnn) ulN1 (some bo))).map (·.cause) = some (some cause67)
#guard (env.build (.notForwarded (.congestion .snssai) ulCiot (some bo))).map (·.payloadType) = some .ciotUserData
#guard (env.build (.notForwarded .maxPduSessions ulN1 (some bo))).map (·.backoff) = some none
#guard (env.build (.notForwarded .maxUpSessions ulN1 none)).map (·.cause) = some (some cause92)
#guard (env.build (.notForwarded .maxUesSlice ulN1 none)).isNone
-- case l2: the Back-off timer value IE of the T3447 congestion reply is required for CIoT user data
#guard (env.build (.notForwarded (.congestion .t3447) ulCiot none)).isNone
#guard (env.build (.notForwarded (.congestion .t3447) ulCiot (some bo))).map (·.backoff) = some (some bo)
#guard (env.build (.notForwarded (.congestion .t3447) ulN1 none)).isSome
-- SMS access type selection
#guard DlEnv.smsAccess true true true true true = some .nonThreeGpp
#guard DlEnv.smsAccess true true false true true = none
#guard DlEnv.smsAccess true true true false true = none
#guard DlEnv.smsAccess true true true true false = none
#guard DlEnv.smsAccess false true true true true = none
#guard DlEnv.smsAccess true false true true true = none
#guard (env.build (.notForwarded .maxUesSlice ulN1 (some bo))).map (·.cause) = some (some cause69)
#guard (env.build (.notForwarded .outsideNsAoS ulN1 (some bo))).map (·.cause) = some (some cause69)
#guard (env.build (.notForwarded .uasNotAllowed ulN1 none)).map (·.cause) = some (some cause79)
#guard (env.build (.notForwarded .serviceArea ulN1 none)).map (·.cause) = some (some cause28)
#guard (env.build (.notForwarded .satellite ulN1 none)).map (·.cause) = some (some cause78)
#guard (env.build (.notForwarded .ciotRouting ulCiot none)).map (·.cause) = some (some cause90)
#guard (env.build (.notForwarded .ciotRouting ulN1 none)).isNone
#guard (env.build (.notForwarded .uppNotAuthorized ulUpp none)).map (·.psi) = some none
#guard (env.build (.notForwarded .uppNotAuthorized ulUpp none)).map (·.cause) = some (some cause94)
#guard (env.build (.notForwarded .nssaa { ulN1 with info := {} } none)).isNone

-- n)
#guard (env.build (.multiple [.sms [1], .ciot [2] psi5])).map (·.payloadType) = some .multiplePayloads
#guard (env.build (.multiple [.sms [1], .multiple []])).isNone
#guard (env.build (.multiple [.sms [1], .eventNotification []])).isSome
#guard (({ env with ueEventNotification := false }).build (.multiple [.eventNotification []])).isNone
#guard (match (env.build (.multiple [.ciot [2] psi5])).map (·.payload) with
  | some (PayloadContainer.multiple [e]) => e.type == .ciotUserData && e.contents == [2] && e.optionals.length == 1
  | _ => false)

/-! ## UE -/

def u0 : UeMm :=
  { tg := { state := .registered .normalService, updateStatus := .updated, guti := some [1],
            taiList := [[2]], lastVisitedTai := some [2], store := .empty },
    ntg := { state := .registered .normalService, updateStatus := .updated, guti := some [1],
             taiList := [[2]], lastVisitedTai := some [2], store := .empty },
    net := .plmn, ePlmns := [[1, 2, 3]], eSnpns := [], usimValid3gpp := true,
    usimValidNon3gpp := true, usimValidNonEps := true, entryValid3gpp := true,
    entryValidNon3gpp := true, counters := {}, counterMax := 5, registrationAttempts := 0,
    serviceRequestAttempts := 0, suci := none, forbiddenOnboarding := [], servingNet := [1, 2, 3] }

def ueEnv : UeBuildEnv :=
  { ueSupportsNaps := true, amfSupportsNaps := true, supportsSnpnCredentials := false,
    snpnAccessMode := false, sorSnpnSiOptional := false, supportsLocalizedSnpn := false,
    supportsUhp := true }

def cfg : UeCfg := { sorEnv := ueEnv }

def dl (t : PayloadType) (b : Bytes) : DlNasTransport :=
  { payloadType := t, payload := plainContainer b }

def acts (f : DlFacts) (m : DlNasTransport) : List DlAct := (handle cfg f u0 m).2
def st (f : DlFacts) (m : DlNasTransport) : UeMm := (handle cfg f u0 m).1

def withCause (c : UInt8) (b : Option BackoffTimer := none) : DlNasTransport :=
  { dl .n1SmInformation [1] with psi := some psi5, cause := some ⟨c⟩, backoff := b }

-- common
#guard (acts {} (dl .sms [1])).head? = some .stopT3346
#guard acts {} (dl .sms [1]) = [.stopT3346, .toSms [1]]
#guard acts {} { dl .lpp [1] with additionalInfo := some [4] } = [.stopT3346, .toLcs .lpp [1] (some [4])]
#guard acts {} { dl .slpp [1] with additionalInfo := some [4] } = [.stopT3346, .toLcs .slpp [1] (some [4])]
#guard acts {} (dl .uePolicy [1]) = [.stopT3346, .uePolicy [1]]
#guard acts {} (dl .serviceLevelAa [1]) = [.stopT3346, .upperLayers .serviceLevelAa [1]]
#guard acts {} { dl .locationServices [1] with additionalInfo := some [4] }
  = [.stopT3346, .toLcs .locationServices [1] (some [4])]
#guard acts {} { dl .locationServices [1] with cause := some ⟨90⟩ } = [.stopT3346, .discard .causeNotExpected]
#guard acts {} { dl .uppCmi [1] with cause := some ⟨94⟩ } = [.stopT3346, .lcsNotAuthorized]
#guard acts {} { dl .uppCmi [1] with cause := some ⟨90⟩ } = [.stopT3346, .discard .causeNotExpected]
#guard acts {} { dl .uppCmi [1] with additionalInfo := some [4] } = [.stopT3346, .toLcs .uppCmi [1] (some [4])]
#guard acts {} { dl .eventNotification [] with payload := .events [.srvccHandoverCancelled, .unused 3 []] }
  = [.stopT3346, .eventNotification [.srvccHandoverCancelled]]

-- a), k): timers
#guard acts {} { dl .n1SmInformation [1] with psi := some psi5 } = [.stopT3346, .to5gsm (some psi5) [1]]
#guard acts { provided := some (none, none) } (dl .ciotUserData [1])
  = [.stopT3346, .stopTimers [.t3396 none, .t3584 none none, .t3585 none], .to5gsm none [1]]
#guard acts { provided := some (some ⟨[3, 1, 2, 3]⟩, some (.sst 1)) } (dl .n1SmInformation [1])
  = [.stopT3346, .stopTimers [.t3396 (some ⟨[3, 1, 2, 3]⟩), .t3584 (some ⟨[3, 1, 2, 3]⟩) (some (.sst 1)),
      .t3585 (some (.sst 1))], .to5gsm none [1]]
#guard acts {} { dl .ciotUserData [1] with cause := some ⟨90⟩ } =
  [.stopT3346, .to5gsmNotFwd .routingFailure none [1] none]
#guard acts {} (dl .ciotUserData [1]) = [.stopT3346, .to5gsm none [1]]
-- l), la): CIoT user data with a cause
def ciotC (c : UInt8) (b : Option BackoffTimer := none) : DlNasTransport :=
  { dl .ciotUserData [1] with psi := some psi5, cause := some ⟨c⟩, backoff := b }
#guard acts {} (ciotC 22 (some bo)) = [.stopT3346, .to5gsmNotFwd .congestionDnn (some psi5) [1] (some bo)]
#guard acts {} (ciotC 67 (some bo)) = [.stopT3346, .to5gsmNotFwd .congestionSnssaiDnn (some psi5) [1] (some bo)]
#guard acts {} (ciotC 69 (some bo)) = [.stopT3346, .to5gsmNotFwd .congestionSnssai (some psi5) [1] (some bo)]
#guard acts {} (ciotC 90 (some bo)) = [.stopT3346, .to5gsmNotFwd .routingFailure (some psi5) [1] none]
-- any other cause: an unexpected-cause indication for the upper layer, no other effect
#guard acts {} (ciotC 3) = [.stopT3346, .ciotUnexpectedCause [1]]
#guard acts {} (ciotC 91 (some bo)) = [.stopT3346, .ciotUnexpectedCause [1]]
#guard acts {} (ciotC 65) = [.stopT3346, .ciotUnexpectedCause [1]]
#guard acts { satelliteFeatures := true } (ciotC 78) = [.stopT3346, .ciotUnexpectedCause [1]]
#guard acts {} (ciotC 28) = [.stopT3346, .ciotUnexpectedCause [1]]
#guard (st {} (ciotC 28)) = u0
#guard (st { satelliteFeatures := true, satelliteNgRan := true } (ciotC 78)) = u0

-- g) causes
def ind (c : UInt8) (b : Option BackoffTimer := some bo) (f : DlFacts := {}) : Option SmInd :=
  match (acts f (withCause c b)) with
  | [_, .to5gsmNotFwd i _ _ _ ] => some i
  | _ :: .to5gsmNotFwd i _ _ _ :: _ => some i
  | _ => none

#guard ind 22 = some .congestionDnn
#guard ind 65 = some .maxPduSessions
#guard ind 67 = some .congestionSnssaiDnn
#guard ind 69 = some .congestionSnssai
#guard ind 90 = some .routingFailure
#guard ind 91 = some .dnnNotSupported
#guard ind 92 = some .insufficientUserPlane
#guard ind 79 = some .uasNotAllowed
#guard ind 28 = some .restrictedServiceArea
#guard ind 3 = some .unexpectedCause
#guard ind 78 = some .unexpectedCause
#guard ind 78 (f := { satelliteFeatures := true }) = some .plmnNotAllowedAtLocation

-- back-off
#guard acts {} (withCause 22 (some bo)) = [.stopT3346, .to5gsmNotFwd .congestionDnn (some psi5) [1] (some bo)]
#guard acts {} (withCause 67 (some bo)) = [.stopT3346, .to5gsmNotFwd .congestionSnssaiDnn (some psi5) [1] (some bo)]
#guard acts {} (withCause 69 (some bo)) = [.stopT3346, .to5gsmNotFwd .congestionSnssai (some psi5) [1] (some bo)]
#guard acts {} (withCause 91 (some bo)) = [.stopT3346, .to5gsmNotFwd .dnnNotSupported (some psi5) [1] (some bo)]
#guard acts {} (withCause 91 none) = [.stopT3346, .to5gsmNotFwd .dnnNotSupported (some psi5) [1] none]
#guard acts {} (withCause 90 (some bo)) = [.stopT3346, .to5gsmNotFwd .routingFailure (some psi5) [1] none]
#guard acts {} (withCause 65 (some bo)) = [.stopT3346, .to5gsmNotFwd .maxPduSessions (some psi5) [1] none]

-- #28
#guard (st {} (withCause 28)).tg.state = .registered .nonAllowedService
#guard (acts {} (withCause 28)).contains .mobilityRegistrationNow
#guard (st { access := .nonThreeGpp } (withCause 28)).ntg.state = .registered .normalService
#guard !(acts { access := .nonThreeGpp } (withCause 28)).contains .mobilityRegistrationNow

-- #78 with satellite features
def f78 : DlFacts := { satelliteFeatures := true, satelliteNgRan := true, location := some [9] }
#guard (st f78 (withCause 78)).tg.state = .deregistered .plmnSearch
#guard (st f78 (withCause 78)).tg.updateStatus = .roamingNotAllowed
#guard (st f78 (withCause 78)).tg.taiList = []
#guard (st f78 (withCause 78)).tg.lastVisitedTai = none
#guard (st f78 (withCause 78)).tg.guti = none
#guard (st f78 (withCause 78)).ePlmns = []
#guard (st { f78 with notSamePlmnOtherAccess := false } (withCause 78)).tg.guti = some [1]
#guard (st { f78 with notSamePlmnOtherAccess := false } (withCause 78)).ePlmns = [[1, 2, 3]]
#guard (st f78 (withCause 78)).ntg = u0.ntg
#guard (acts f78 (withCause 78)).contains .noUlTransportOfData
#guard (acts f78 (withCause 78)).contains .plmnSelection
#guard (acts f78 (withCause 78)).contains (.storeForbidden .plmnNotAllowedAtLocation [1, 2, 3] (some [9]))
#guard (acts { f78 with satelliteNgRan := false } (withCause 78)).contains
  (.storeForbidden .lspPlmnNotAllowedAtLocation [1, 2, 3] (some [9]))
#guard !(acts f78 (withCause 78)).contains .epsUpdateStatusSet
#guard !(acts f78 (withCause 78)).contains .enterEmmDeregistered
#guard (acts { f78 with singleRegistration := true } (withCause 78)).contains .epsUpdateStatusSet
#guard (acts { f78 with singleRegistration := true } (withCause 78)).contains .epsDeleteIdentities
#guard (acts { f78 with singleRegistration := true } (withCause 78)).contains .enterEmmDeregistered
-- not a satellite PLMN: abnormal, unexpected cause, state unchanged
#guard st {} (withCause 78) = u0
#guard !(acts {} (withCause 78)).contains .noUlTransportOfData

-- SOR
def sor (s : SorFacts) : List DlAct := acts { sor := s } (dl .sorTransparent [1])
#guard sor { checksPass := false } = [.stopT3346, .discard .sorCheckFailed, .sorAnnexC]
#guard sor {} = [.stopT3346, .sorStoreCounter, .sorReplacePlmnList, .sorAnnexC]
#guard sor { plmnList := false } = [.stopT3346, .sorStoreCounter, .sorSmsToUicc, .sorAnnexC]
/- Without a list of preferred combinations nothing is replaced. -/
#guard sor { listProvided := false } = [.stopT3346, .sorStoreCounter, .sorAnnexC]
#guard sor { ackRequested := true } = [.stopT3346, .sorStoreCounter, .sorReplacePlmnList,
  .sorAck ⟨true, false, false⟩, .sorAnnexC]
#guard sor { plmnList := false, ackRequested := true } = [.stopT3346, .sorStoreCounter, .sorSmsToUicc, .sorAnnexC]
#guard sor { plmnList := false, ackRequested := true, uiccOk := true }
  = [.stopT3346, .sorStoreCounter, .sorSmsToUicc, .sorAck ⟨true, false, false⟩, .sorAnnexC]
#guard sor { hasSnpnSi := true, storeCmci := true, hasSnpnSiLs := true } =
  [.stopT3346, .sorStoreCounter, .sorReplacePlmnList, .sorReplaceSnpnSi, .sorStoreCmci,
   .sorReplaceSnpnSiLs, .sorAnnexC]
#guard (handle { cfg with sorEnv := { ueEnv with supportsLocalizedSnpn := true } }
  { sor := { ackRequested := true } } u0 (dl .sorTransparent [1])).2.contains
  (.sorAck ⟨true, false, true⟩)

-- UE parameters update
def upu (p : UpuFacts) : List DlAct := acts { upu := p } (dl .ueParametersUpdate [1])
#guard upu { checksPass := false } = [.stopT3346, .discard .upuCheckFailed]
#guard upu {} = [.stopT3346, .upuStoreCounter, .upuUseContainerHeader]
#guard upu { protectedHeader := true } = [.stopT3346, .upuStoreCounter, .upuUseProtectedHeader]
#guard upu { routingIndicatorData := true, ackRequested := true, uiccOk := true } =
  [.stopT3346, .upuStoreCounter, .upuUseContainerHeader, .upuAck, .upuSmsToUicc]
#guard upu { routingIndicatorData := true, ackRequested := true } =
  [.stopT3346, .upuStoreCounter, .upuUseContainerHeader, .upuSmsToUicc]
#guard upu { routingIndicatorData := true, refresh := true, regRequested := true, registered3gpp := true, sameNet := false } =
  [.stopT3346, .upuStoreCounter, .upuUseContainerHeader, .upuSmsToUicc, .upuReRegistration .via3gpp true]
#guard upu { routingIndicatorData := true, refresh := true, regRequested := true, registeredNon3gpp := true, emergencyNon3gpp := true, sameNet := true } =
  [.stopT3346, .upuStoreCounter, .upuUseContainerHeader, .upuSmsToUicc,
   .upuReRegistration .viaNon3gppAfterEmergency true]
-- registered over both accesses: the procedure of each access (C1, C2 or C3)
#guard upu { routingIndicatorData := true, refresh := true, regRequested := true, registered3gpp := true, registeredNon3gpp := true, sameNet := true } =
  [.stopT3346, .upuStoreCounter, .upuUseContainerHeader, .upuSmsToUicc,
   .upuReRegistration .via3gpp false, .upuReRegistration .viaNon3gpp false, .upuDeleteGutiAfterBoth]
#guard upu { routingIndicatorData := true, refresh := true, regRequested := true, registered3gpp := true, registeredNon3gpp := true, sameNet := false, emergencyNon3gpp := true } =
  [.stopT3346, .upuStoreCounter, .upuUseContainerHeader, .upuSmsToUicc,
   .upuReRegistration .via3gpp true, .upuReRegistration .viaNon3gppAfterEmergency true]
#guard upu { routingIndicatorData := true, regRequested := true, registered3gpp := true } =
  [.stopT3346, .upuStoreCounter, .upuUseContainerHeader, .upuSmsToUicc]
#guard upu { defaultNssaiData := true, ackRequested := true, regRequested := true } =
  [.stopT3346, .upuStoreCounter, .upuUseContainerHeader, .upuAck, .upuReplaceDefaultNssai,
   .upuMobilityRegistrationWhenIdle]
#guard upu { defaultNssaiData := true, routingIndicatorData := true, ackRequested := true, regRequested := true } =
  [.stopT3346, .upuStoreCounter, .upuUseContainerHeader, .upuSmsToUicc, .upuReplaceDefaultNssai]
#guard upu { defaultNssaiData := true, oldDefaultNssaiUsed := true } =
  [.stopT3346, .upuStoreCounter, .upuUseContainerHeader, .upuReplaceDefaultNssai,
   .upuMobilityRegistrationWhenIdle]
#guard upu { disasterData := true, ackRequested := true } =
  [.stopT3346, .upuStoreCounter, .upuUseContainerHeader, .upuAck, .upuStoreDisasterInfo]
#guard upu { disasterData := true, defaultNssaiData := true, ackRequested := true } =
  [.stopT3346, .upuStoreCounter, .upuUseContainerHeader, .upuAck, .upuReplaceDefaultNssai,
   .upuStoreDisasterInfo]
#guard upu { meRoutingIndicatorData := true, ackRequested := true, regRequested := true, registered3gpp := true, registeredNon3gpp := true, sameNet := true } =
  [.stopT3346, .upuStoreCounter, .upuUseContainerHeader, .upuAck, .upuSetRoutingIndicator,
   .upuReRegistration .viaBoth true]
#guard upu { meRoutingIndicatorData := true, regRequested := true, registered3gpp := true } =
  [.stopT3346, .upuStoreCounter, .upuUseContainerHeader, .upuSetRoutingIndicator,
   .upuReRegistration .via3gpp true]
#guard upu { meRoutingIndicatorData := true, regRequested := true, registeredNon3gpp := true } =
  [.stopT3346, .upuStoreCounter, .upuUseContainerHeader, .upuSetRoutingIndicator,
   .upuReRegistration .viaNon3gpp true]

-- n)
def mEntry (t : PayloadType) (b : Bytes) : PayloadEntry := ⟨t, [], b⟩
def multi (es : List PayloadEntry) : DlNasTransport :=
  { payloadType := .multiplePayloads, payload := .multiple es }
#guard acts {} (multi []) = [.stopT3346, .discard .emptyMultiple]
#guard acts {} (multi [mEntry .sms [1], mEntry .uePolicy [2]]) = [.stopT3346, .toSms [1], .uePolicy [2]]
#guard acts {} (multi [mEntry .multiplePayloads [1]]) = [.stopT3346, .discard .nestedMultiple]
#guard acts {} (multi [⟨.n1SmInformation, [⟨0x12, [5]⟩, ⟨0x58, [90]⟩, ⟨0x37, [0x21]⟩, ⟨0x99, [1]⟩], [1]⟩])
  = [.stopT3346, .to5gsmNotFwd .routingFailure (some psi5) [1] none]
#guard (ofEntry ⟨.n1SmInformation, [⟨0x12, [5]⟩, ⟨0x58, [22]⟩, ⟨0x37, [0x21]⟩, ⟨0x24, [8]⟩], [1]⟩)
  = { payloadType := .n1SmInformation, payload := plainContainer [1], psi := some psi5,
      additionalInfo := some [8], cause := some ⟨22⟩, backoff := some bo }
#guard acts {} (multi [⟨.n1SmInformation, [⟨0x12, [5]⟩, ⟨0x58, [22]⟩, ⟨0x37, [0x21]⟩], [1]⟩])
  = [.stopT3346, .to5gsmNotFwd .congestionDnn (some psi5) [1] (some bo)]

-- round trip: what the AMF builds, the UE handles
#guard (env.build (.multiple [.notForwarded (.congestion .dnn) ulN1 (some bo), .sms [3]])).map
  (fun m => (acts {} m)) =
  some [.stopT3346, .to5gsmNotFwd .congestionDnn (some psi5) [0xC1, 0xFF] (some bo), .toSms [3]]
#guard (env.build (.notForwarded .serviceArea ulN1 none)).map (fun m => (st {} m).tg.state)
  = some (.registered .nonAllowedService)

/-! ## The steps of the re-registrations -/

/-- A configuration change in the routing indicator, with a registration requested. -/
private def upuRouting : UpuFacts :=
  { checksPass := true, routingIndicatorData := true, meRoutingIndicatorData := true,
    regRequested := true }

#guard reRegistrationsI { upuRouting with refresh := true, registeredNon3gpp := true }
  == [[.releaseN1Locally .nonThreeGpp, .enterIdle .nonThreeGpp false, .deregister .nonThreeGpp,
    .deleteGuti, .initialRegistration]]
#guard reRegistrationsI upuRouting == []
#guard reRegistrationsIv { upuRouting with registered3gpp := true }
  == [[.waitEmergencyServices .threeGpp, .enterIdle .threeGpp true, .deregister .threeGpp,
    .deleteGuti, .initialRegistration]]

end FiveGLean.TS24501.MM.Transport.NetTests
