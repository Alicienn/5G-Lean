/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.RegAcceptProofs

/-!
# Executable runs of the REGISTRATION ACCEPT of an initial registration

Toy values only: PLMN identities, TAIs, S-NSSAIs and IE payloads are one-byte
octet strings with no meaning; the decoder of `hook` is a one-byte toy format.
-/

namespace FiveGLean.TS24501.MM.Reg.Accept.Tests

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM FiveGLean.TS24501.MM.Reg
open FiveGLean.TS24501.MM.Reg.Accept

def acc0 : AccessData :=
  { state := .registeredInitiated, updateStatus := .notUpdated, guti := none,
    taiList := [[1]], lastVisitedTai := none, store := Store.empty }

def ue0 : UeMm :=
  { tg := acc0, ntg := { acc0 with state := .registered .normalService, updateStatus := .updated },
    net := .plmn, ePlmns := [[9]], eSnpns := [], usimValid3gpp := true, usimValidNon3gpp := true,
    usimValidNonEps := true, entryValid3gpp := true, entryValidNon3gpp := true,
    counters := { gprs := 2, nonGprs := 1, nonThreeGpp := 3 }, counterMax := 3,
    registrationAttempts := 4, serviceRequestAttempts := 0, suci := some [5],
    forbiddenOnboarding := [], servingNet := [0x21] }

def cfg0 : UeConfig := { access := .threeGpp, kind := .initial, registeredNet := [0x21] }

/-! ## UE side -/

def msg1 : RegistrationAccept :=
  { registrationResult := { access := .threeGpp, smsAllowed := true }, guti := some [0xAA],
    taiList := some [[2], [3]], equivalentPlmns := some [[0x22], [9]], t3512 := some (.ticks 54),
    t3502 := some (.ticks 12), allowedNssai := some [[1]], configuredNssai := some [[1], [2]] }

def r1 := ueHandle { cfg0 with forbiddenPlmns := [[9]] } ue0 msg1

#guard (r1.1.acc .threeGpp).guti = some [0xAA]
#guard (r1.1.acc .threeGpp).taiList = [[2], [3]]
#guard (r1.1.acc .threeGpp).state = .registered .normalService
#guard (r1.1.acc .threeGpp).updateStatus = .updated
#guard r1.1.registrationAttempts = 0
#guard r1.1.counters.gprs = 0 && r1.1.counters.nonGprs = 0 && r1.1.counters.nonThreeGpp = 3
#guard r1.1.suci = none
-- the forbidden PLMN [9] is removed, the registered PLMN added
#guard r1.1.ePlmns = [[0x22], [0x21]]
#guard r1.2.head? = some (.sendRegistrationComplete none)
#guard r1.2.contains (.useTimerValue .t3512 (.ticks 54))
#guard r1.2.contains (.stopTimer .t3519)
-- the NSSAI is stored for the registered PLMN only: no TAI of the registration area belongs to [0x22]
#guard r1.2.contains (.storeAllowedNssai [[0x21]] [[2], [3]] [[1]])
def r1' := ueHandle { cfg0 with taiPlmn := fun t => if t == [3] then [0x22] else [0x21] } ue0 msg1
#guard r1'.2.contains (.storeAllowedNssai [[0x21], [0x22]] [[2], [3]] [[1]])
#guard r1.2.contains (.deleteNssrg)
#guard r1.2.contains (.resetPlmnAttemptCounter [0x21] .threeGpp)
#guard r1.2.contains (.setNssaiInclusionMode .d)
#guard (view cfg0 msg1) = { t3502 := some 12, needsComplete := true }
-- a release for steering of roaming needs a container that passes the counter check
-- Never removed from the forbidden PLMN lists for an emergency registration, whatever the
-- disaster roaming result says; removed for a disaster roaming registration accepted for
-- normal service.
def msgNormalDisaster : RegistrationAccept :=
  { registrationResult := { access := .threeGpp, disaster := some .acceptedAsNormalRegistration } }
#guard forbiddenActions { cfg0 with kind := .emergency } .plmn msgNormalDisaster = []
#guard forbiddenActions { cfg0 with kind := .disasterRoaming } .plmn msgNormalDisaster =
  [.removeFromForbiddenPlmnLists [0x21]]

def msgSorTc : RegistrationAccept := { msg1 with sorTransparentContainer := some { listType := .plmnIdAndAct } }
#guard releasesAfterSor { cfg0 with seeksOtherNet := true, releaseN1OnSor := true } msgSorTc
#guard !releasesAfterSor { cfg0 with seeksOtherNet := true, releaseN1OnSor := true, sorCounterOk := false } msgSorTc

-- no list of equivalent PLMNs: the stored list is deleted; no 5G-GUTI: no REGISTRATION COMPLETE
def msg2 : RegistrationAccept := { registrationResult := { access := .threeGpp } }
def r2 := ueHandle cfg0 ue0 msg2
#guard r2.1.ePlmns = []
#guard (r2.1.acc .threeGpp).guti = none
#guard (r2.1.acc .threeGpp).taiList = [[1]]
#guard r2.1.suci = some [5]
#guard !(r2.2.any fun | .sendRegistrationComplete _ => true | _ => false)
#guard (view cfg0 msg2).needsComplete = false

-- MICO with all PLMN registration area: the TAI list is deleted
def r3 := ueHandle cfg0 ue0 { msg2 with micoIndication := some { allPlmnRegistrationArea := true } }
#guard (r3.1.acc .threeGpp).taiList = []
#guard r3.2.contains .allTaisOfPlmnAreRegistrationArea

-- result "3GPP access": the registered non-3GPP access of the same PLMN is deregistered
def r4 := ueHandle { cfg0 with otherAccessSameNet := true } ue0 msg2
#guard (r4.1.acc .nonThreeGpp).state = .deregistered .attemptingRegistration
#guard (r4.1.acc .nonThreeGpp).updateStatus = .notUpdated
def r4' := ueHandle cfg0 ue0 msg2
#guard (r4'.1.acc .nonThreeGpp).state = .registered .normalService

-- CAG: registered PLMN entry without the "only via CAG" indication, via a CAG cell
-- whose CAG-IDs are not authorized: LIMITED-SERVICE and a cell search
def cagMsg : RegistrationAccept :=
  { msg2 with cagInformation := some { extended := false, entries := [{ plmn := [0x21], onlyViaCag := false, allowedCagIds := [] }] } }
def r5 := ueHandle { cfg0 with caps := { cag := true }, viaCagCell := true, currentCellCagAuthorized := false } ue0 cagMsg
#guard (r5.1.acc .threeGpp).state = .registered .limitedService
#guard r5.2.contains .searchSuitableCell
#guard r5.2.head? = some (.sendRegistrationComplete none)

-- rejected NSSAI for the maximum number of UEs: back-off timer T3526
def r6 := ueHandle cfg0 ue0
  { msg2 with extendedRejectedNssai := some [{ snssai := [7], cause := .maxUes, backoff := some (.ticks 30) },
                                             { snssai := [8], cause := .maxUes, backoff := some (.ticks 0) }] }
#guard r6.2.contains (.startT3526 [7] 30)
#guard !(r6.2.contains (.startT3526 [8] 0))

-- SOR: container passing the checks, UE attempts service on another PLMN, release chosen
def sorMsg : RegistrationAccept :=
  { msg2 with sorTransparentContainer := some { listType := .securedPacket, counter := 3, payload := [4], ackRequested := true } }
def r7 := ueHandle { cfg0 with seeksOtherNet := true, releaseN1OnSor := true, sorExpected := true } ue0 sorMsg
#guard r7.2.contains (.sorStoreCounter 3)
#guard r7.2.contains (.sorSecuredPacketToUicc [4])
#guard r7.2.getLast? = some .releaseN1Locally
#guard r7.2.head? = some (.sendRegistrationComplete (some (true, false, false)))
def r7' := ueHandle { cfg0 with sorIntegrityOk := false, sorExpected := true } ue0 sorMsg
#guard r7'.2.contains .sorDiscard
-- no acknowledgement when the container failed the integrity check or none is requested
#guard r7'.2.head? = some (.sendRegistrationComplete none)
def sorMsg2 : RegistrationAccept :=
  { msg2 with sorTransparentContainer := some { listType := .securedPacket, counter := 3, payload := [4] } }
#guard (ueHandle cfg0 ue0 sorMsg2).2.head? = some (.sendRegistrationComplete none)
-- SOR-SNPN-SI (and -LS) only with no list of preferred PLMNs, in SNPN access operation mode
def sorMsg3 : RegistrationAccept :=
  { msg2 with sorTransparentContainer := some { listType := .plmnIdAndAct, listProvided := false, snpnSi := some [6], snpnSiLs := some [7] } }
#guard (ueHandle { cfg0 with snpnAccessMode := true } ue0 sorMsg3).2.contains (.sorReplaceSnpnSi [6])
#guard (ueHandle { cfg0 with snpnAccessMode := true } ue0 sorMsg3).2.contains (.sorReplaceSnpnSiLs [7])
#guard !((ueHandle cfg0 ue0 sorMsg3).2.contains (.sorReplaceSnpnSi [6]))
#guard !((ueHandle cfg0 ue0 sorMsg3).2.contains (.sorReplaceSnpnSiLs [7]))
def sorMsg4 : RegistrationAccept :=
  { msg2 with sorTransparentContainer := some { listType := .plmnIdAndAct, listProvided := false, snpnSiLs := some [7] } }
#guard (ueHandle { cfg0 with snpnAccessMode := true } ue0 sorMsg4).2.contains (.sorReplaceSnpnSiLs [7])

-- T3526 expiry removes the S-NSSAI from the rejected NSSAI for the maximum number of UEs
#guard t3526Expiry [7] = [.removeRejectedMaxUes [7]]

-- radio capability ID deletion: followed by a mobility registration update
def r10 := ueHandle { cfg0 with caps := { racs := true } } ue0 { msg2 with ueRadioCapabilityIdDeletion := true }
#guard r10.2.contains (.deleteNetworkAssignedRadioCapabilityIds [0x21] false)
#guard r10.2.contains .initiateMobilityRegistrationOverExistingConnection

-- network slicing subscription change: forbidden TAs added for the rejection are removed
#guard (ueHandle cfg0 ue0 { msg2 with networkSlicingSubscriptionChanged := some true }).2.contains .removeForbiddenTaisAddedForRejectedSnssai

-- on-demand NSSAI: the timers of the deleted S-NSSAIs are stopped
#guard (ueHandle { cfg0 with storedOnDemandSnssais := [[1], [2]], onDemandSnssaisOf := fun i => i.map fun b => [b] } ue0
  { msg2 with onDemandNssai := some [2] }).2.contains (.stopSliceDeregistrationInactivityTimers [[1]])

-- UUAA pending: the restrictions on registration for UAS and on the USS/C2 PDU session
def r11 := ueHandle { cfg0 with hasCaaUavId := true } ue0 { msg2 with serviceLevelAa := some { pending := true } }
#guard r11.2.contains .noRegistrationForUasUntilUuaaCompleted && r11.2.contains .noUssOrC2PduSessionUntilUuaaSuccess

-- the network features for the upper layers only for the capabilities of the UE
def r12 := ueHandle { cfg0 with imsVoicePsCapable := true } ue0 { msg2 with networkFeatureSupport := some { imsVoPs := true, lcs := true } }
#guard r12.2.contains (.provideToUpperLayers { imsVoPs := true })

-- T3448: zero is ignored
def r8 := ueHandle cfg0 ue0 { msg2 with t3448 := some (.ticks 0) }
#guard !(r8.2.contains (.startT3448 (.ticks 0)))
def r8' := ueHandle cfg0 ue0 { msg2 with t3448 := some (.ticks 9) }
#guard r8'.2.contains (.startT3448 (.ticks 9))

-- the hook with a toy decoder
def decode : Bytes → Option RegistrationAccept
  | [1] => some msg1
  | [2] => some msg2
  | _ => none
#guard ((hook cfg0 decode ue0 ⟨none, false⟩ [1]).acc .threeGpp).guti = some [0xAA]
#guard hook cfg0 decode ue0 ⟨none, false⟩ [9] = ue0

/-! ## AMF side -/

def amf0 : AmfConfig :=
  { newGuti := some [0xAA], candidateTais := [[2], [3], [4]], isNbN1Tai := fun t => t == [4],
    equivalentPlmns := [[0x22]], micoAccepted := true, t3512Default := .ticks 54,
    t3512Policy := fun r => .ticks (r.getD 100), t3502 := some (.ticks 12),
    nonThreeGppDeregistrationTimer := .ticks 7,
    features := { imsVoPs := true, emf := .nrOnly, n1Release := true, rejectPaging := true, pagingRestriction := true },
    supportsN26 := false, subscribedDnns := [[1]], ladnConfigured := [⟨[1], [[3]]⟩, ⟨[2], [[9]]⟩],
    slice := { allowedOfRequested := [[1], [2]], rejected := [⟨[5], .currentPlmn, none⟩],
               maxUesReached := [([6], some (.ticks 20))] } }

def req0 : ReqFacts := { access := .threeGpp, kind := .initial }

def caps1 : Caps := { s1Mode := true, erNssai := true, n1Release := true, rejectPaging := true, pagingRestriction := true, esi := true }
def req1 : ReqFacts := { req0 with micoRequested := some {}, requestedT3512 := some 99, requestedNssai := some [[1], [5], [6]], caps := caps1 }
def a1 := build amf0 req1

#guard a1.guti = some [0xAA]
#guard a1.taiList = some [[2], [3]]
#guard a1.equivalentPlmns = some [[0x22]]
#guard a1.equivalentSnpns = none
#guard a1.t3512 = some (.ticks 99)
#guard a1.nonThreeGppDeregistrationTimer = none
#guard a1.micoIndication = some {}
#guard a1.allowedNssai = some [[1], [2]]
#guard a1.rejectedNssai = none
#guard a1.extendedRejectedNssai = some [⟨[5], .currentPlmn, none⟩, ⟨[6], .maxUes, some (.ticks 20)⟩]
#guard a1.networkFeatureSupport.map (·.iwkN26) = some true
#guard a1.networkFeatureSupport.map (·.pagingRestriction) = some true
#guard a1.networkFeatureSupport.map (·.emf) = some .nrOnly
#guard a1.registrationResult.smsAllowed = false
#guard startsT3550 req0 a1 = true

-- non-3GPP access: single TAI, non-3GPP de-registration timer instead of T3512; no
-- rejected NSSAI for UEs without extended rejected NSSAI
def a2 := build amf0 { req0 with access := .nonThreeGpp, requestedNssai := some [[1], [5]] }
#guard a2.taiList = some [[2]]
#guard a2.t3512 = none
#guard a2.nonThreeGppDeregistrationTimer = some (.ticks 7)
#guard a2.rejectedNssai = some [⟨[5], .currentPlmn, none⟩, ⟨[6], .currentRegistrationArea, none⟩]
#guard a2.extendedRejectedNssai = none

-- all PLMN registration area: no TAI list
def a3 := build { amf0 with allPlmnRegistrationArea := true } { req0 with micoRequested := some {} }
#guard a3.taiList = none
#guard a3.micoIndication = some { allPlmnRegistrationArea := true }

-- emergency, NB-N1 mode: TAI list of NB-N1 TAIs only
def a4 := build amf0 { req0 with nbN1Mode := true }
#guard a4.taiList = some [[4]]

-- SMS over NAS
def a5 := build { amf0 with smsfSelectionOk := true, smsfConfirmed := true, smsAllowedByNetwork := true } { req0 with smsRequested := some true }
#guard a5.registrationResult.smsAllowed = true
-- an unsuccessful SMSF selection never allows SMS over NAS
#guard (build { amf0 with smsfConfirmed := true, smsAllowedByNetwork := true } { req0 with smsRequested := some true }).registrationResult.smsAllowed = false
#guard (build amf0 { req0 with smsRequested := some true }).registrationResult.smsAllowed = false

-- LADN: the requested LADN DNNs absent from the subscribed list are not determined
#guard (ladnDnns { amf0 with subscribedDnns := [[1]] } { req0 with ladnIndication := some [[1], [2]] } [[3], [9]]) = [⟨[1], [[3]]⟩]
-- extended LADN information: determined DNNs, S-NSSAI in the allowed/partially allowed NSSAI, service area in the registration area
def amfL : AmfConfig := { amf0 with subscribedDnns := [[1], [2]], extendedLadn := [⟨[1], [7], [[3], [4]]⟩, ⟨[1], [8], [[3]]⟩, ⟨[2], [7], [[9]]⟩] }
#guard extendedLadnInfo amfL req0 [[3]] [[7]] = [⟨[1], [7], [[3]]⟩]
#guard (ladnIes amfL { req0 with caps := { ladnDs := true } } [[3]] [[7]]).2 = some [⟨[1], [7], [[3]]⟩]
-- UE without LADN-DS: the extended LADN information is provided as LADN information only for a single S-NSSAI subscription
def amfL2 : AmfConfig := { amfL with ladnConfigured := [], provideLadnInfoForExtended := true }
#guard (ladnIes amfL2 req0 [[3]] [[7]]).1 = none
#guard (ladnIes { amfL2 with extendedLadn := [⟨[1], [7], [[3]]⟩] } req0 [[3]] [[7]]).1 = some [⟨[1], [[3]]⟩]
#guard (ladnIes { amfL2 with extendedLadn := [⟨[1], [7], [[3]]⟩], multiSnssaiSubscribedLadn := [[1]] } req0 [[3]] [[7]]).1 = none

-- LADN: the subscribed LADN DNN whose service area meets the registration area
#guard (ladnDnns amf0 req0 [[2], [3]]) = [⟨[1], [[3]]⟩]
#guard (ladnDnns amf0 { req0 with ladnIndication := some [] } [[2], [3]]) = [⟨[1], [[3]]⟩]
-- the LADN service area is restricted to the registration area
#guard (ladnDnns { amf0 with ladnConfigured := [⟨[1], [[3], [9]]⟩] } req0 [[2], [3]]) = [⟨[1], [[3]]⟩]

def ctx0 : AmfCtx := { state := .registered }

-- the AMF waits for the SMSF confirmation before sending the ACCEPT
#guard (acceptWhenReady { amf0 with smsfSelectionOk := true } { req0 with smsRequested := some true }).isNone
#guard (acceptWhenReady { amf0 with smsfSelectionOk := true, smsfConfirmed := true, smsAllowedByNetwork := true } { req0 with smsRequested := some true }).map (·.registrationResult.smsAllowed) = some true
#guard (acceptWhenReady { amf0 with smsfSelectionOk := true, smsfActivationFailed := true } { req0 with smsRequested := some true }).map (·.registrationResult.smsAllowed) = some false

-- the follow-on request is ignored while T3447 runs (no release prevented), except for high priority access and emergency
#guard releasesImmediately { amf0 with t3447Running := true } { req0 with followOnPending := true }
#guard !releasesImmediately amf0 { req0 with followOnPending := true }
#guard !releasesImmediately { amf0 with t3447Running := true, highPriorityAccess := true } { req0 with followOnPending := true }
#guard !releasesImmediately { amf0 with t3447Running := true } { req0 with followOnPending := true, kind := .emergency }
#guard releasesImmediately { amf0 with v2xOrA2xOrProSeAuthorized := true, keepConnectionForProSe := false } req0

-- UUAA-MM: the pending indication needs the aerial subscription and the operator policy; UAS services not allowed otherwise
def amfU : AmfConfig := { amf0 with aerialSubscriptionValid := true, uuaaDuringRegistration := true }
#guard serviceLevelAaIe amfU { req0 with hasCaaUavId := true } = some { pending := true }
#guard serviceLevelAaIe { amfU with aerialSubscriptionValid := false } { req0 with hasCaaUavId := true } = none
#guard serviceLevelAaIe { amfU with uuaaDuringRegistration := false } { req0 with hasCaaUavId := true } = none
#guard serviceLevelAaIe { amfU with uuaaValidResult := true } { req0 with hasCaaUavId := true } = some { pending := false, response := some [1] }
#guard uasNotAllowedMark { amf0 with uuaaNeeded := true, acceptWithoutUas := true } req0
#guard !uasNotAllowedMark { amf0 with uuaaNeeded := true, acceptWithoutUas := true } { req0 with hasCaaUavId := true }
#guard (amfAfterSend { amf0 with uuaaNeeded := true, acceptWithoutUas := true } req0 ctx0 a1).1.uasNotAllowed

-- the 5GMM context stores the negotiated parameters
#guard (amfAfterSend { amf0 with wusAccepted := true, wusPaging := some [3] } { req0 with caps := { wusAssistance := true }, kind := .emergency } ctx0 a1).1.wusAssistance = some [3]
#guard (amfAfterSend amf0 req0 ctx0 { a1 with negotiatedDrx := some [5], negotiatedNbN1Drx := some [6] }).1.negotiatedNbN1Drx = some [6]
#guard (amfAfterSend amf0 req0 ctx0 { a1 with unavailabilityConfiguration := some { duration := some 4, start := some 9 } }).1.unavailabilityStart = some 9

-- the TAI list: all S-NSSAIs of the allowed NSSAI are available
#guard assignTaiList { amf0 with taiSupportsSnssai := fun t x => !(t == [2] && x == [1]) } req0 [[1]] = [[3]]
#guard assignTaiList amf0 req0 [[1]] = [[2], [3]]

-- 5G-GUTI already allocated by the generic UE configuration update
#guard (gutiIe { amf0 with gutiAllocatedByConfigUpdate := true }).isNone

-- feature authorization HPASE needs the UE capability; LCS-UPP with multiple connections; RestrictEC per mode
#guard featureAuthorizationIe { amf0 with hpase := true } req0 = none
#guard featureAuthorizationIe { amf0 with hpase := true } { req0 with caps := { hpase := true } } = some { hpase := true }
#guard (networkFeatures { amf0 with features := { mlcsup := true } } { req0 with caps := { mlcsup := true } }).lcsUpp
#guard (networkFeatures { amf0 with features := { restrictEc := .ceModeB } } { req0 with caps := { restrictEc := true }, nbN1Mode := true }).restrictEc = .unrestricted
#guard (networkFeatures { amf0 with features := { restrictEc := .ceModeB } } { req0 with caps := { restrictEc := true } }).restrictEc = .ceModeB

-- slicing: default S-NSSAIs
def sl0 : SliceCfg := { defaultSnssais := [[1], [2]], nssaaSubject := [[1]], nssaaSucceeded := [] }
-- not for onboarding services in SNPN
#guard allowedList { sl0 with nssaaSubject := [] } { req0 with kind := .snpnOnboarding } = []
#guard allowedList { sl0 with nssaaSubject := [] } req0 = [[1], [2]]
-- default S-NSSAIs subject to NSSAA go to the pending NSSAI, with the NSSAA indicator when there is no allowed NSSAI
#guard pendingList sl0 { req0 with caps := { nssaa := true } } = [[1]]
#guard allowedList sl0 { req0 with caps := { nssaa := true } } = [[2]]
def amfS : AmfConfig := { amf0 with slice := { sl0 with defaultSnssais := [[1]] } }
#guard (nssaiIes amfS { req0 with caps := { nssaa := true } }).pending = some [[1]]
#guard (nssaiIes amfS { req0 with caps := { nssaa := true } }).nssaaToBePerformed
-- alternative S-NSSAI: in the allowed and configured NSSAI
def slAlt : SliceCfg := { allowedOfRequested := [[1]], alternative := [([5], [6])], configured := [[1]] }
#guard allowedList slAlt { req0 with requestedNssai := some [[1]], caps := { sliceReplacement := true } } = [[1], [6]]
#guard configuredIe slAlt { req0 with caps := { sliceReplacement := true } } = some [[1], [6]]
#guard allowedList { slAlt with replacedAvailable := [[5]] } { req0 with requestedNssai := some [[1]], caps := { sliceReplacement := true } } = [[1]]
-- an alternative S-NSSAI that would break the common NSSRG value is left out
#guard allowedList { slAlt with nssrgCommon := fun l => l.length < 2 } { req0 with requestedNssai := some [[1]], caps := { sliceReplacement := true } } = [[1]]
-- the partially allowed NSSAI without the replaced S-NSSAI outside its area of service
#guard (nssaiIes { amf0 with slice := { partiallyAllowed := [[4], [5]], replacedOutsideAos := [[5]] } } { req0 with caps := { partialNssai := true } }).partiallyAllowed = some [[4]]
-- time validity: a requested S-NSSAI that becomes available again forces the configured NSSAI and the time validity information
def slT : SliceCfg := { timeUnavailable := [[3]], neverAvailable := [[4]], configured := [[1], [3], [4]], timeValidityCurrent := [0xEE] }
def reqT : ReqFacts := { req0 with requestedNssai := some [[3]], caps := { timeValidity := true } }
#guard configuredIe slT reqT = some [[1], [3]]
#guard (nssaiIes { amf0 with slice := slT } reqT).timeValidity = some [0xEE]
-- a UE not supporting time validity gets the S-NSSAIs in the rejected NSSAI for the current registration area
#guard (rejectedList slT { reqT with caps := {} }).map (·.snssai) = [[3]]
-- NSSRG information with a new configured NSSAI
#guard (nssaiIes { amf0 with slice := { hasNewConfigured := true, hasNssrg := true, nssrgCurrent := [0xAB], configured := [[1]] } } { req0 with caps := { nssrg := true } }).nssrg = some [0xAB]
-- the common NSSRG constraint is enforced
#guard allowedList { allowedOfRequested := [[1], [2]], nssrgCommon := fun l => l.length < 2 } { req0 with requestedNssai := some [[1], [2]] } = []

-- capability octets are truncated to the maximum length
#guard storeCapabilityOctets { amf0 with maxLen5gmmCap := 2 } [1, 2, 3] [4] [5, 6] = ([1, 2], [4], [5, 6])

-- T3550 and REGISTRATION COMPLETE at the AMF
#guard (amfAfterSend amf0 req0 ctx0 a1).1.state = .commonProcedureInitiated
#guard (amfAfterSend amf0 req0 ctx0 a1).2 = [.start .t3550 6]
#guard (amfAfterSend amf0 req0 ctx0 { a1 with guti := none, configuredNssai := none }).1.state = .registered
#guard (amfOnComplete ctx0 { a1 with lpWusStatus := some true }).1.lpWusDisabled = true
#guard (amfOnComplete { ctx0 with lpWusDisabled := true } { a1 with lpWusStatus := some false }).1.lpWusDisabled = false
#guard (amfOnComplete ctx0 a1).1.validGuti = some [0xAA]

-- the ACCEPT built by the AMF, handled by the UE
def r9 := ueHandle cfg0 ue0 a1
#guard (r9.1.acc .threeGpp).taiList = [[2], [3]]
#guard (r9.1.acc .threeGpp).guti = some [0xAA]

end FiveGLean.TS24501.MM.Reg.Accept.Tests
