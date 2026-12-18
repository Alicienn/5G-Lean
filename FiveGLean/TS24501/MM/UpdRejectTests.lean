/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.UpdRejectProofs

/-!
# Executable runs of the handling of a rejected mobility or periodic registration update

Toy values only: identities are one-byte strings and the decoder of the raw IEs is a
stub that returns fixed facts.
-/

namespace FiveGLean.TS24501.MM.Upd.RejectTests

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM
open FiveGLean.TS24501.MM.Upd.Reject
open FiveGLean.TS24501.MM.Reg (RejectOutcome)
open FiveGLean.TS24501.MM.Reg.Reject (RejectFacts UeAction TimerValue ForbiddenList CagFacts NssaiFacts RejectedSnssai NssaiCause)

def acc0 : AccessData :=
  { state := .registeredInitiated, updateStatus := .updated, guti := some [7],
    taiList := [[1], [2]], lastVisitedTai := some [1], store := Store.empty }

def ue0 : UeMm :=
  { tg := acc0, ntg := { acc0 with state := .registeredInitiated }, net := .plmn,
    ePlmns := [[9]], eSnpns := [], usimValid3gpp := true, usimValidNon3gpp := true,
    usimValidNonEps := true, entryValid3gpp := true, entryValidNon3gpp := true, counters := {},
    counterMax := 3, registrationAttempts := 4, serviceRequestAttempts := 0, suci := some [5],
    forbiddenOnboarding := [], servingNet := [0x21] }

def ueSnpn : UeMm := { ue0 with net := .snpn false false, eSnpns := [[8]] }

def cfg : Reject.Config := {}
def cfgN : Reject.Config := { base := { access := .nonThreeGpp } }
def cfgSingle : Reject.Config := { base := { singleRegistration := true } }

def rf : RejectFacts := { currentTai := [2] }
def facts : Facts := { base := rf }

/-! ## Causes #3, #6 and #7: as for the initial registration, with the TAU handling -/

#guard (handle cfg ue0 3 facts).2.1 == .handled
#guard (handle cfg ue0 3 facts).1.tg.state == .deregistered .noSupi
#guard (handle cfg ue0 3 facts).1.tg.updateStatus == .roamingNotAllowed
#guard (handle cfg ue0 3 facts).1.tg.guti == none
#guard (handle cfg ue0 3 facts).1.usimValid3gpp == false
#guard (handle cfg ue0 7 facts).1.ePlmns == [[9]]
#guard (handle cfgSingle ue0 6 facts).2.2.contains (.emm (.tauRejected 6))
#guard !(handle cfgSingle ue0 6 facts).2.2.contains (.emm (.eps true true false))

/-! ## Cause #9 -/

#guard (handle cfg ue0 9 facts).2.1 == .handled
#guard (handle cfg ue0 9 facts).1.tg.updateStatus == .notUpdated
#guard (handle cfg ue0 9 facts).1.tg.guti == none
#guard (handle cfg ue0 9 facts).1.tg.taiList == []
#guard (handle cfg ue0 9 facts).1.tg.lastVisitedTai == none
#guard (handle cfg ue0 9 facts).1.tg.state == .deregistered .normalService
#guard (handle cfg ue0 9 facts).1.registrationAttempts == 4
#guard (handle cfg ue0 9 facts).2.2 == [.initiateInitialRegistration]
-- Emergency PDU session: no new initial registration.
#guard (handle cfg ue0 9 { facts with emergencyPdu := true }).2.2 == []
-- Emergency services fallback: select an E-UTRA cell, no new initial registration.
#guard (handle cfg ue0 9 { facts with esFallback := true }).2.2 == [.selectEutraForEsFallback]
#guard (handle cfgSingle ue0 9 { facts with esFallback := true, changedToS1 := true }).2.2 ==
  [.selectEutraForEsFallback, .base (.disableN1 .threeGpp), .emm (.tauRejected 9)]

/-! ## Cause #10 -/

#guard (handle cfg ue0 10 facts).1.tg.state == .deregistered .normalService
#guard (handle cfg ue0 10 facts).1.tg.guti == some [7]
#guard (handle cfg ue0 10 facts).2.2 == [.initiateInitialRegistration]
#guard (handle cfgSingle ue0 10 facts).2.2 == [.initiateInitialRegistration, .emm (.emmStateOnly 10)]
-- The mapped context is deleted, the native one is kept.
def mappedCtx : SecCtx := { ksi := ⟨.mapped, 2⟩, kamf := [], algs := some ⟨1, 1⟩, tx := Tx.fresh, rx := Rx.fresh }
def nativeCtx : SecCtx := { ksi := ⟨.native, 1⟩, kamf := [], algs := some ⟨1, 1⟩, tx := Tx.fresh, rx := Rx.fresh }
def ueMapped : UeMm := { ue0 with tg := { acc0 with store := ⟨some mappedCtx, some nativeCtx⟩ } }
#guard (handle cfg ueMapped 10 facts).1.tg.store.current == none
#guard (handle cfg ueMapped 10 facts).1.tg.store.nonCurrent == some nativeCtx

/-! ## Causes #11, #12 and #13 -/

#guard (handle cfg ue0 11 facts).1.tg.state == .deregistered .plmnSearch
#guard (handle cfg ue0 11 facts).1.tg.updateStatus == .roamingNotAllowed
#guard (handle cfg ue0 11 facts).1.registrationAttempts == 0
#guard (handle cfg ue0 11 facts).2.2 ==
  [.base (.storeForbidden .forbiddenPlmn [0x21] {}), .base .plmnSelection,
   .base (.setCounterMax .plmnSpecific [.threeGpp, .nonThreeGpp])]
#guard (handle cfgN ue0 11 facts).1.ntg.state == .deregistered .limitedService
#guard (handle cfg ueSnpn 11 { facts with base := { rf with cellSnpn := true } }).2.1 == .abnormal false
-- The Disaster return wait range IE is stored by a MINT UE only.
#guard (handle { cfg with supportsMint := true } ue0 11 { facts with disasterReturnWait := some [5] }).2.2.contains (.storeDisasterReturnWait [5])
#guard !(handle cfg ue0 11 { facts with disasterReturnWait := some [5] }).2.2.contains (.storeDisasterReturnWait [5])
-- #12: identities deleted, regional list.
#guard (handle cfg ue0 12 facts).1.tg.guti == none
#guard (handle cfg ue0 12 facts).1.tg.state == .deregistered .limitedService
#guard (handle cfg ue0 12 facts).2.2.contains (.base (.storeForbidden .tai5gsRegional [2] { accesses := [.threeGpp] }))
-- #13: the registered UE keeps its 5G-GUTI, removes the current TAI from the TAI list, and
-- is in 5GMM-REGISTERED.PLMN-SEARCH.
#guard (handle cfg ue0 13 facts).1.tg.state == .registered .plmnSearch
#guard (handle cfg ue0 13 facts).1.tg.guti == some [7]
#guard (handle cfg ue0 13 facts).1.tg.taiList == [[1]]
#guard (handle cfg ue0 13 facts).1.tg.updateStatus == .roamingNotAllowed
#guard (handle cfg ue0 13 facts).1.ePlmns == []
#guard (handle cfg ue0 13 facts).1.registrationAttempts == 0
#guard (handle cfg ue0 13 facts).2.2 ==
  [.base (.storeForbidden .tai5gsRoaming [2] { accesses := [.threeGpp] }), .base .plmnSelection]
#guard (handle cfgN ue0 13 facts).1.ntg.state == .registered .limitedService
#guard (handle cfgN ue0 13 facts).2.2.contains (.base .networkSelectionNon3gpp)
-- Registered to the same PLMN over both accesses: the equivalent PLMNs are kept.
#guard (handle cfg ue0 13 { facts with base := { rf with samePlmnBothAccesses := true } }).1.ePlmns == [[9]]
-- S1 mode with dual registration: the PLMN is chosen as in clause 4.8.3, nothing is stored.
#guard (handle cfg ue0 13 { facts with base := { rf with dualRegistrationS1 := true } }).2.2 == [.base .plmnChosenPer4_8_3]
#guard (handle cfg ue0 13 { facts with base := { rf with dualRegistrationS1 := true } }).1.tg.taiList == [[1], [2]]
-- A shared network: the TAI is constructed from the chosen PLMN identity, and the serving network is unchanged.
#guard (handle cfg ue0 13 { facts with shared := some ⟨[0x22], [0x22, 3]⟩ }).2.2.contains
  (.base (.storeForbidden .tai5gsRoaming [0x22, 3] { accesses := [.threeGpp] }))
#guard (handle cfg ue0 13 { facts with shared := some ⟨[0x22], [0x22, 3]⟩ }).1.servingNet == [0x21]
#guard (handle cfg ue0 11 { facts with shared := some ⟨[0x22], [0x22, 3]⟩ }).2.2.contains
  (.base (.storeForbidden .forbiddenPlmn [0x22] {}))

/-! ## Cause #15 -/

#guard (handle cfg ue0 15 facts).1.tg.state == .registered .limitedService
#guard (handle cfg ue0 15 facts).1.tg.guti == some [7]
#guard (handle cfg ue0 15 facts).1.tg.taiList == [[1]]
#guard (handle cfg ue0 15 facts).2.2 ==
  [.base (.storeForbidden .tai5gsRoaming [2] { accesses := [.threeGpp] }), .base .searchSuitableCell]
#guard (handle cfg ue0 15 { facts with esFallback := true }).2.2.contains .selectEutraForEsFallback
#guard !(handle cfg ue0 15 { facts with esFallback := true }).2.2.contains (.base .searchSuitableCell)
#guard (handle cfgN ue0 15 facts).2.1 == .abnormal false
-- The forbidden TAI IE is present: the current TAI is not stored.
#guard (handle cfg ue0 15 { facts with base := { rf with forbiddenRoaming := some [[4]] } }).1.tg.taiList == [[1], [2]]

/-! ## Cause #22 -/

def t3346 : RejectFacts := { rf with t3346 := some (.ticks 6) }
#guard (handle cfg ue0 22 { facts with base := t3346 }).2.1 == .handled
#guard (handle cfg ue0 22 { facts with base := t3346 }).1.tg.state == .registered .attemptingRegistrationUpdate
#guard (handle cfg ue0 22 { facts with base := t3346 }).1.tg.updateStatus == .notUpdated
#guard (handle cfg ue0 22 { facts with base := t3346 }).1.registrationAttempts == 0
#guard (handle cfg ue0 22 { facts with base := t3346 }).2.2 ==
  [.base .stopT3346, .base (.startT3346 (some 6)), .base .stayInCellReselection]
#guard (handle cfg ue0 22 { facts with base := { t3346 with integrityChecked := false } }).2.2.contains (.base (.startT3346 none))
-- Emergency PDU session: only the timer actions.
#guard (handle cfg ue0 22 { facts with base := t3346, emergencyPdu := true }).1.tg.updateStatus == .updated
#guard (handle cfg ue0 22 { facts with base := t3346, accessCategory := 5 }).2.2.contains .notifyCongestion
#guard !(handle cfg ue0 22 { facts with base := t3346, accessCategory := 3 }).2.2.contains .notifyCongestion
-- A T3346 value of zero, deactivated, or none is an abnormal case.
#guard (handle cfg ue0 22 { facts with base := { rf with t3346 := some (.ticks 0) } }).2.1 == .abnormal false
#guard (handle cfg ue0 22 { facts with base := { rf with t3346 := some .deactivated } }).2.1 == .abnormal false
#guard (handle cfg ue0 22 facts).2.1 == .abnormal false

/-! ## Causes #27, #31, #36 -/

#guard (handle cfg ue0 27 facts).1.tg.state == .registered .limitedService
#guard (handle cfg ue0 27 facts).1.tg.guti == some [7]
#guard (handle cfg ue0 27 facts).1.tg.updateStatus == .roamingNotAllowed
#guard (handle cfg ue0 27 facts).2.2.contains (.base (.disableN1 .nonThreeGpp))
#guard !(handle cfg ue0 27 { facts with base := { rf with integrityChecked := false } }).2.2.contains (.base (.disableN1 .nonThreeGpp))
#guard (handle cfgSingle ue0 27 facts).2.2.contains (.emm (.eps true false true))
def cfgCiot : Reject.Config := { base := { indicatedCiot := true, indicatedS1 := true } }
#guard (handle cfgCiot ue0 31 facts).1.tg.state == .registered .limitedService
#guard (handle cfgCiot ue0 31 facts).1.tg.guti == some [7]
#guard (handle cfgCiot ue0 31 facts).2.2.contains (.base .enableEutra)
#guard (handle cfg ue0 31 facts).2.1 == .abnormal false
#guard (handle { cfgCiot with base := { cfgCiot.base with access := .nonThreeGpp } } ue0 31 facts).2.1 == .abnormal false
#guard (handle { base := { iabNode := true } } ue0 36 facts).1.tg.state == .deregistered .plmnSearch
#guard (handle cfg ue0 36 facts).2.1 == .abnormal false

/-! ## Cause #62 -/

def nssai62 : RejectFacts :=
  { rf with rejectedNssai := [{ snssai := [1], cause := .notAvailableInPlmnOrSnpn }] }
#guard (handle cfg ue0 62 { facts with base := nssai62 }).1.tg.state == .registered .attemptingRegistrationUpdate
#guard (handle cfg ue0 62 { facts with base := nssai62 }).1.tg.updateStatus == .notUpdated
#guard (handle cfg ue0 62 { facts with base := nssai62 }).1.tg.guti == some [7]
#guard (handle cfg ue0 62 { facts with base := nssai62 }).2.2 ==
  [.base (.storeRejectedNssai .notAvailableInPlmnOrSnpn [[1]])]
#guard (handle cfgSingle ue0 62 { facts with base := nssai62 }).2.2.contains (.emm (.eps false false true))
-- All S-NSSAIs rejected for the registration area, integrity protected: REGISTERED.LIMITED-SERVICE.
def nssaiArea : RejectFacts :=
  { rf with rejectedNssai := [{ snssai := [1], cause := .notAvailableInRegistrationArea }],
            nssai := { hasAllowedOrConfigured := true, allRejectedSomeRegArea := true } }
#guard (handle cfg ue0 62 { facts with base := nssaiArea }).1.tg.state == .registered .limitedService
#guard (handle cfg ue0 62 { facts with base := nssaiArea }).2.2.contains (.base .searchSuitableCell)
-- Without integrity protection: clause 5.3.20.2.
#guard (handle cfg ue0 62 { facts with base := { nssai62 with integrityChecked := false } }).2.2 == [.base (.clause5_3_20_2 62)]

/-! ## Causes #72 to #82 -/

#guard (handle cfgN ue0 72 facts).1.ntg.state == .deregistered .normalService
#guard (handle cfgN ue0 72 facts).1.ntg.guti == none
#guard (handle cfgN ue0 72 { facts with base := { rf with samePlmnBothAccesses := true } }).1.ntg.guti == some [7]
#guard (handle cfg ue0 72 facts).2.1 == .abnormal false
#guard (handle cfgSingle ue0 73 facts).2.2.contains (.emm (.eps true true false))
#guard (handle cfg ue0 73 facts).1.tg.state == .deregistered .plmnSearch
#guard (handle cfg ueSnpn 73 { facts with base := { rf with cellSnpn := true } }).2.1 == .abnormal false
#guard (handle cfg ueSnpn 74 { facts with base := { rf with cellSnpn := true } }).1.tg.state == .deregistered .plmnSearch
#guard (handle cfg ue0 74 facts).2.1 == .abnormal false
#guard (handle cfg ue0 75 facts).2.1 == .abnormal false
-- #76: discarded without integrity protection, abnormal over non-3GPP access.
def cag76 : RejectFacts := { rf with cag := { fromCagCell := true, entryExists := true } }
#guard (handle cfg ue0 76 { facts with base := { cag76 with integrityChecked := false } }) == (ue0, .discarded, [.base .discardMessage])
#guard (handle cfg ue0 76 { facts with base := cag76 }).1.tg.state == .registered .limitedService
#guard (handle cfg ue0 76 { facts with base := cag76 }).1.tg.guti == some [7]
#guard (handle cfg ue0 76 { facts with base := { cag76 with cag := { cag76.cag with entryOnlyViaCag := true } } }).1.tg.state == .registered .plmnSearch
#guard (handle cfgN ue0 76 { facts with base := cag76 }).2.1 == .abnormal false
#guard (handle cfgSingle ue0 76 { facts with base := cag76 }).2.2.contains (.emm (.eps true false true))
#guard (handle cfg ue0 77 facts).2.1 == .abnormal false
def sat : RejectFacts := { rf with satelliteFeaturesCell := true, satelliteAccess := true, location := some [8] }
#guard (handle cfg ue0 78 { facts with base := sat }).1.tg.state == .deregistered .plmnSearch
#guard (handle cfg ue0 78 { facts with base := sat }).1.tg.guti == none
#guard (handle cfg ue0 78 { facts with base := { sat with samePlmnBothAccesses := true } }).1.tg.guti == some [7]
#guard (handle cfg ue0 78 facts).2.1 == .abnormal false
#guard (handle cfg ue0 78 { facts with base := { sat with integrityChecked := false } }).2.1 == .discarded
-- #79 and #80 keep the identities of the registered UE.
#guard (handle cfg ue0 79 { facts with base := { rf with uavIdIncluded := true } }).1.tg.state == .registered .attemptingRegistrationUpdate
#guard (handle cfg ue0 79 facts).2.1 == .abnormal false
def dis : RejectFacts := { rf with disasterRoamingRequest := true }
#guard (handle cfg ue0 80 { facts with base := dis }).1.tg.state == .registered .plmnSearch
#guard (handle cfg ue0 80 { facts with base := dis }).1.tg.guti == some [7]
#guard (handle cfg ue0 80 { facts with base := dis }).1.tg.updateStatus == .notUpdated
#guard (handle cfg ue0 80 facts).2.1 == .abnormal false
#guard (handle cfgSingle ue0 80 { facts with base := dis }).2.2.contains (.emm (.eps false false true))
-- #81 and #82.
#guard (handle { base := { access := .nonThreeGpp, supportsSliceBasedN3iwf := true } } ue0 81 { facts with base := { rf with usesN3iwf := true } }).1.ntg.updateStatus == .notUpdated
#guard (handle cfg ue0 81 { facts with base := { rf with usesN3iwf := true } }).2.1 == .abnormal false
#guard (handle cfg ue0 82 { facts with base := { rf with integrityChecked := false } }).2.1 == .discarded

/-! ## Causes that clause 5.5.1.3.5 does not list -/

#guard (handle cfg ue0 95 facts).2.1 == .abnormal true
#guard (handle cfg ue0 111 facts).2.1 == .abnormal true
#guard (handle { base := { counterToFive := false } } ue0 96 facts).2.1 == .abnormal false
#guard (handle cfg ue0 5 facts).2.1 == .abnormal false
-- There is no emergency exception for the counter of clause 5.5.1.3.7 case d.
#guard (handle cfg ue0 97 { facts with emergencyPdu := true }).2.1 == .abnormal true
#guard (handle cfg ue0 95 facts).1 == ue0
-- The satellite IEs are stored whatever the cause.
#guard (handle cfg ue0 95 { facts with base := { rf with satelliteAccess := true, forbiddenRegional := some [[6]] } }).2.2 ==
  [.base (.storeForbidden .tai5gsRegional [6] {})]

/-! ## The hook -/

def dec : Bytes → Facts := fun _ => facts
#guard hook cfg dec ue0 9 [] == ((handle cfg ue0 9 facts).1, .handled)
#guard (hook cfg dec ue0 95 []).2 == .abnormal true
#guard hookActions cfg dec ue0 9 [] == [.initiateInitialRegistration]
def hk : Upd.Hooks := hooks cfg dec (fun u _ => ([], u, [])) (fun u _ _ => u)
#guard (hk.reject ue0 13 []).2 == .handled
#guard (hk.reject ue0 13 []).1.tg.state == .registered .plmnSearch

/-! ## The AMF -/

#guard decide { s1ToN1IntegrityFailure := true, contextRetrievable := true } == some .proceedAsAccept
#guard decide { s1ToN1IntegrityFailure := true } == some .identification
#guard decide { s1ToN1IntegrityFailure := true, useIdentification := false } == none
#guard decide { s1ToN1IntegrityFailure := true, needsReject := true } == some (.reject { cause := 9 } false)
#guard decide { mintDisasterEnded := true, plmnForbiddenForUe := true } == some (.reject { cause := 11 } false)
#guard decide { mintDisasterEnded := true, includeDisasterReturnWait := true } == some (.reject { cause := 13 } true)
#guard decide { base := { generalCongestion := true } } == some (.reject { cause := 22, assignT3346 := true } false)
#guard decide { base := { ciotRedirect := true } } == some (.reject { cause := 31 } false)
#guard decide {} == none

/-! ## Clauses 5.5.1.3.6, 5.5.1.3.6A and 5.5.1.3.6B -/

def pduSame : PduCtx := { sameSelectedPlmn := true, choice := .informUpperLayers }
def pduRetry : PduCtx := { sameSelectedPlmn := true, choice := .tryAgain }
def pduOther : PduCtx := { sameSelectedPlmn := false, choice := .tryAgain }
#guard notAcceptedPdu pduSame false == [.actionsOf5_5_1_3_5, .informUpperLayers false]
#guard notAcceptedPdu pduRetry false == [.actionsOf5_5_1_3_5, .deregisterLocally, .initiateEmergencyRegistration]
#guard notAcceptedPdu pduSame true == [.actionsOfAuthenticationReject, .informUpperLayers false]
#guard notAcceptedPdu pduOther false == [.actionsOf5_5_1_3_5]
#guard abnormalPdu pduSame .b == [.actionsOf5_5_1_3_7, .informUpperLayers true]
#guard abnormalPdu pduRetry .g == [.actionsOf5_5_1_3_7, .deregisterLocally, .initiateEmergencyRegistration]
#guard abnormalPdu pduOther .c == [.actionsOf5_5_1_3_7]

def esIdle : EsCtx := { attemptsSelectEutra := false, campedSamePlmn := true }
def esSelect : EsCtx := { attemptsSelectEutra := true, campedSamePlmn := true }
#guard esFallbackFails esIdle (.abnormal .b) == [.actionsOf5_5_1_3_7, .informUpperLayers true]
#guard esFallbackFails esIdle (.abnormal .e) == [.actionsOf5_5_1_3_7, .informUpperLayers false]
#guard esFallbackFails esIdle .notAccepted == [.actionsOf5_5_1_3_5, .informUpperLayers false]
#guard esFallbackFails esIdle .authenticationReject == [.actionsOfAuthenticationReject, .informUpperLayers false]
#guard esFallbackFails esSelect .notAccepted == [.actionsOf5_5_1_3_5]
#guard esFallbackFails { esIdle with campedSamePlmn := false } (.abnormal .g) == [.actionsOf5_5_1_3_7]
#guard abortForPendingEsFallback true true true true esIdle ==
  [.abortUpdate, .stopT3510, .releaseNasConnectionLocally, .actionsOf5_5_1_3_5, .informUpperLayers false]
#guard abortForPendingEsFallback false true true true esIdle == []
#guard abortForPendingEsFallback true false true true esIdle == []
#guard abortForPendingEsFallback true true true false esIdle == []


-- F2: the rejection the AMF needs wins over a retrievable context (literal reading); the other reading is a field
#guard decide { s1ToN1IntegrityFailure := true, contextRetrievable := true, needsReject := true } == some (.reject { cause := 9 } false)
#guard decide { s1ToN1IntegrityFailure := true, contextRetrievable := true, needsReject := true, rejectOverridesContext := false } == some .proceedAsAccept
-- F3: a UE that does not support CAG is handled as in bullet i) of clause 5.5.1.3.8
#guard decide { base := { cagRestriction := true } } == some .asClause5_5_1_3_8_i
-- F4: the Access technology utilization control IE has the type "current PLMN" and the restricted technology
#guard decide { base := { accessTechControl := true }, cellAccessTech := [5] } == some (.reject { cause := 15, integrityProtected := true, accessTechControlIe := true } false (some { type := .currentPlmn, restrictedTech := [5] }))
-- F5: #62 only when no emergency PDU session has been established
#guard decide { base := { noNetworkSlices := true }, noEmergencyPduSession := false } == none
-- F1: the TAIs of the registration area are stored when the reject comes from one of them
#guard forbidRegArea { base := { currentTai := [2] }, registrationAreaTais := [[1], [2]] } (.storeForbidden .tai5gsRoaming [2] { memorizeNssaiRegArea := true }) == [.storeForbidden .tai5gsRoaming [1] { memorizeNssaiRegArea := true }, .storeForbidden .tai5gsRoaming [2] { memorizeNssaiRegArea := true }]
#guard forbidRegArea { base := { currentTai := [3] }, registrationAreaTais := [[1], [2]] } (.storeForbidden .tai5gsRoaming [3] { memorizeNssaiRegArea := true }) == [.storeForbidden .tai5gsRoaming [3] { memorizeNssaiRegArea := true }]
-- F10: no memorizing when the UE has an allowed or configured NSSAI
#guard forbidRegArea { base := { currentTai := [3], nssai := { hasAllowedOrConfigured := true } } } (.storeForbidden .tai5gsRoaming [3] { memorizeNssaiRegArea := true }) == [.storeForbidden .tai5gsRoaming [3] {}]
-- F11, F12
#guard onT3526Expiry [7] == [.base (.removeMaxUesRejected [7])]
#guard uavIdMayBeIncluded true false == false && uavIdMayBeIncluded true true

end FiveGLean.TS24501.MM.Upd.RejectTests
