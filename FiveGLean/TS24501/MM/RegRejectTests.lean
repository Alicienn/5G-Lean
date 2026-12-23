/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.RegRejectProofs

/-!
# Executable runs of the REGISTRATION REJECT handling

Toy values only: identities are one-byte strings, the decoder of the raw IEs is a
stub that returns fixed facts, and the timers are all ten ticks.
-/

namespace FiveGLean.TS24501.MM.Reg.RejectTests

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM FiveGLean.TS24501.MM.Reg
open FiveGLean.TS24501.MM.Reg.Reject

def acc0 : AccessData :=
  { state := .registeredInitiated, updateStatus := .updated, guti := some [7],
    taiList := [[1]], lastVisitedTai := some [1], store := Store.empty }

def ue0 : UeMm :=
  { tg := acc0, ntg := { acc0 with state := .deregistered .normalService }, net := .plmn,
    ePlmns := [[9]], eSnpns := [], usimValid3gpp := true, usimValidNon3gpp := true,
    usimValidNonEps := true, entryValid3gpp := true, entryValidNon3gpp := true, counters := {},
    counterMax := 3, registrationAttempts := 4, serviceRequestAttempts := 0, suci := some [5],
    forbiddenOnboarding := [], servingNet := [0x21] }

def ueSnpn : UeMm := { ue0 with net := .snpn false false, eSnpns := [[8]] }

def cfg : Reject.Config := {}

def facts : RejectFacts := { currentTai := [2] }

/-! ## Causes #3, #6 and #7 -/

def r3 := handle cfg ue0 3 facts

#guard r3.2.1 == .handled
#guard r3.1.usimValid3gpp == false
#guard r3.1.usimValidNon3gpp == false
#guard r3.1.tg.updateStatus == .roamingNotAllowed
#guard r3.1.tg.guti == none
#guard r3.1.tg.taiList == []
#guard r3.1.tg.state == .deregistered .noSupi
#guard r3.1.ePlmns == []
#guard r3.1.counters.gprs == 3
#guard r3.1.counters.nonThreeGpp == 3

-- Without integrity protection (secure exchange established): counters unchanged.
#guard (handle cfg ue0 3 { facts with integrityChecked := false }).1.counters.gprs == 0
-- #7 keeps the list of equivalent PLMNs.
#guard (handle cfg ue0 7 facts).1.ePlmns == [[9]]
-- Only #62 is delegated to clause 5.3.20.2: #3 without integrity protection keeps its own handling.
#guard (handle cfg ue0 3 { facts with integrityChecked := false }).2.2 == []
#guard (handle cfg ue0 3 { facts with integrityChecked := false }).1.tg.state == .deregistered .noSupi
-- #6 emits the EMM handling for the same cause value 6.
#guard (handle { cfg with singleRegistration := true } ue0 6 facts).2.2.contains (.emm (.attachRejectedSameCause 6))
-- SNPN, no credentials holder: the entry becomes invalid.
#guard (handle cfg ueSnpn 3 facts).1.entryValid3gpp == false
-- Onboarding: the SNPN is permanently forbidden for onboarding and the counter is reset.
def ueOnb : UeMm := { ue0 with net := .snpn true false }
#guard (handle cfg ueOnb 7 facts).1.forbiddenOnboarding == [[0x21]]
#guard (handle cfg ueOnb 7 facts).1.registrationAttempts == 0
#guard (handle cfg ueOnb 7 facts).1.tg.state == .deregistered .plmnSearch
-- Single-registration mode over 3GPP access: the EMM handling and the non-EPS invalidity.
#guard (handle { cfg with singleRegistration := true } ue0 3 facts).1.usimValidNonEps == false
#guard (handle { cfg with singleRegistration := true } ue0 3 facts).2.2.contains (.emm (.attachRejectedSameCause 3))
-- The other access is handled too when supported.
#guard (handle { cfg with supportsOtherAccess := true } ue0 3 facts).1.ntg.state == .deregistered .noSupi

/-! ## Forbidden lists -/

#guard (handle cfg ue0 11 facts).2.2 ==
  [.storeForbidden .forbiddenPlmn [0x21] {}, .plmnSelection, .setCounterMax .plmnSpecific [.threeGpp, .nonThreeGpp]]
#guard (handle cfg ue0 11 facts).1.registrationAttempts == 0
#guard (handle cfg ue0 11 facts).1.tg.state == .deregistered .plmnSearch
#guard (handle cfg ue0 11 facts).1.ePlmns == []
#guard (handle { cfg with t3245Configured := true } ue0 11 facts).2.2.contains .startT3245
#guard (handle cfg ueSnpn 11 { facts with cellSnpn := true }).2.1 == .abnormal false
#guard (handle cfg ue0 12 facts).2.2 == [.storeForbidden .tai5gsRegional [2] { accesses := [.threeGpp] }]
#guard (handle cfg ue0 12 { facts with integrityChecked := false }).2.2 ==
  [.storeForbidden .tai5gsRegional [2] { accesses := [.threeGpp], memorizeNonIntegrity := true }]
#guard (handle cfg ue0 12 facts).1.tg.state == .deregistered .limitedService
#guard (handle cfg ue0 12 facts).1.tg.guti == none
#guard (handle cfg ue0 12 { facts with samePlmnBothAccesses := true }).1.tg.guti == some [7]
#guard (handle cfg ue0 13 facts).1.ePlmns == []
#guard (handle { cfg with plmnSearchOnCause13 := true } ue0 13 facts).1.tg.state == .deregistered .plmnSearch
#guard (handle cfg ue0 15 facts).2.2.contains .searchSuitableCell
#guard (handle cfg ue0 15 { facts with accessTechControl := some [1] }).2.2 ==
  [.storeForbidden .plmnAccessTechRestrictions [0x21] { accessTechControl := some [1] }, .searchSuitableCell]
#guard (handle { cfg with access := .nonThreeGpp } ue0 15 facts).2.1 == .abnormal false

/-! ## Cause #22 -/

#guard (handle cfg ue0 22 { facts with t3346 := some (.ticks 100) }).2.2 ==
  [.stopT3346, .startT3346 (some 100), .stayInCellReselection]
#guard (handle cfg ue0 22 { facts with t3346 := some (.ticks 100), integrityChecked := false }).2.2 ==
  [.stopT3346, .startT3346 none, .stayInCellReselection]
#guard (handle cfg ue0 22 { facts with t3346 := some (.ticks 100) }).1.tg.state == .deregistered .attemptingRegistration
#guard (handle cfg ue0 22 { facts with t3346 := some (.ticks 100) }).1.tg.updateStatus == .notUpdated
#guard (handle cfg ue0 22 { facts with t3346 := some (.ticks 100) }).1.registrationAttempts == 0
#guard (handle cfg ue0 22 { facts with t3346 := some .zero }).2.1 == .abnormal false
#guard (handle cfg ue0 22 { facts with t3346 := some .deactivated }).2.1 == .abnormal false
#guard (handle cfg ue0 22 facts).2.1 == .abnormal false

/-! ## Causes #27, #31, #36 -/

#guard (handle cfg ue0 27 facts).2.2 ==
  [.setCounterMax .plmnN1Mode [.threeGpp, .nonThreeGpp], .disableN1 .threeGpp, .disableN1 .nonThreeGpp]
#guard (handle cfg ue0 27 { facts with integrityChecked := false }).2.2 == [.disableN1 .threeGpp]
#guard (handle cfg ue0 31 facts).2.1 == .abnormal false
#guard (handle { cfg with indicatedCiot := true, indicatedS1 := true } ue0 31 facts).1.tg.state == .deregistered .noCellAvailable
#guard (handle { cfg with indicatedCiot := true, indicatedS1 := true } ue0 31 facts).2.2.contains .enableEutra
#guard (handle cfg ue0 36 facts).2.1 == .abnormal false
#guard (handle { cfg with iabNode := true } ue0 36 facts).1.ePlmns == []
#guard (handle { cfg with iabNode := true } ueSnpn 36 facts).2.2.contains .snpnSelection

/-! ## Cause #62 -/

def nss : List RejectedSnssai :=
  [⟨[1], .notAvailableInPlmnOrSnpn, none⟩, ⟨[2], .maxUesReached, some (.ticks 50)⟩, ⟨[3], .maxUesReached, some .zero⟩]

#guard (handle { cfg with defaultBackoff := 7 } ue0 62 { facts with rejectedNssai := nss }).2.2 ==
  [.storeRejectedNssai .notAvailableInPlmnOrSnpn [[1]], .storeRejectedNssai .maxUesReached [[2]],
   .stopT3526 [2], .startT3526 [2] 50]
#guard (handle cfg ue0 62 { facts with rejectedNssai := nss }).1.tg.state == .deregistered .attemptingRegistration
#guard (handle cfg ue0 62 { facts with rejectedNssai := nss, integrityChecked := false }).2.2 == [.clause5_3_20_2 62]
-- All S-NSSAIs rejected, one for the registration area, integrity protected: forbidden TAI, limited service.
#guard (handle cfg ue0 62 { facts with nssai := { hasAllowedOrConfigured := true, allRejectedSomeRegArea := true } }).2.2 ==
  [.storeForbidden .tai5gsRoaming [2] { accesses := [.threeGpp], memorizeNssaiRegArea := true }, .searchSuitableCell]
#guard (handle cfg ue0 62 { facts with nssai := { hasAllowedOrConfigured := true, allRejectedSomeRegArea := true } }).1.tg.state == .deregistered .limitedService

/-! ## Causes #72 to #82 -/

#guard (handle cfg ue0 72 facts).2.1 == .abnormal false
#guard (handle { cfg with access := .nonThreeGpp } ue0 72 facts).2.2 ==
  [.setCounterMax .plmnN1Mode [.nonThreeGpp], .disableN1 .nonThreeGpp]
#guard (handle cfg ue0 73 facts).2.2 == [.storeForbidden .forbiddenPlmn [0x21] {}, .plmnSelection,
  .setCounterMax .plmnSpecific [.threeGpp, .nonThreeGpp]]
#guard (handle cfg ue0 73 { facts with cellSnpn := true }).2.1 == .handled
#guard (handle cfg ueSnpn 73 { facts with cellSnpn := true }).2.1 == .abnormal false
#guard (handle cfg ue0 74 facts).2.1 == .abnormal false
#guard (handle cfg ueSnpn 74 { facts with cellSnpn := true }).1.eSnpns == []
#guard (handle cfg ueSnpn 74 { facts with cellSnpn := true }).2.2 ==
  [.storeForbidden .snpnTemporary [0x21] { accesses := [.threeGpp], subscriberEntry := true }, .snpnSelection,
   .setCounterMax .snpnSpecific [.threeGpp, .nonThreeGpp]]
#guard (handle cfg ueSnpn 75 { facts with cellSnpn := true }).2.1 == .abnormal false
#guard (handle cfg ueSnpn 75 { facts with cellSnpn := true, snpnGloballyUnique := true }).2.2.head? ==
  some (.storeForbidden .snpnPermanent [0x21] { accesses := [.threeGpp], subscriberEntry := true })
-- #76 and #78 without integrity protection are discarded.
#guard (handle cfg ue0 76 { facts with integrityChecked := false }) == (ue0, .handled, [.discardMessage])
#guard (handle cfg ue0 78 { facts with integrityChecked := false }).2.2 == [.discardMessage]
#guard (handle cfg ue0 76 { facts with cag := { received := some [1], fromCagCell := true, inHplmnOrEhplmn := true } }).2.2 ==
  [.cagReplaceList [1], .searchSuitableCell]
#guard (handle cfg ue0 76 { facts with cag := { fromCagCell := false, authorizedCagId := false } }).2.2 ==
  [.cagStoreOnlyViaCagIndication, .plmnSelection]
#guard (handle { cfg with access := .nonThreeGpp } ue0 76 facts).2.1 == .abnormal false
#guard (handle cfg ue0 77 facts).2.1 == .abnormal false
#guard (handle cfg ue0 77 { facts with wireline := .rgCrg }).2.2 == [.clause5_3_23]
#guard (handle cfg ue0 78 facts).2.1 == .abnormal false
#guard (handle cfg ue0 78 { facts with satelliteFeaturesCell := true, satelliteAccess := true, location := some [4] }).2.2 ==
  [.storeForbidden .plmnNotAllowedAtLocation [0x21] { location := some [4] }, .startLocationTimer, .plmnSelection]
#guard (handle cfg ue0 79 facts).2.1 == .abnormal false
#guard (handle cfg ue0 79 { facts with uavIdIncluded := true }).2.2 == [.suppressUavId]
#guard (handle cfg ue0 80 facts).2.1 == .abnormal false
#guard (handle cfg ue0 80 { facts with disasterRoamingRequest := true }).2.2 ==
  [.barDisasterRoaming true 43200 86400, .barDisasterRoaming false 180 600, .plmnSelection,
   .setCounterMax .disasterPlmnSpecific [.threeGpp]]
#guard (handle { cfg with access := .nonThreeGpp, supportsSliceBasedN3iwf := true, useN3iwfId := true } ue0 81
  { facts with usesN3iwf := true, n3iwfId := some [9] }).2.2 == [.useN3iwfId [9], .afterNewN3iwfDeleteIds]
#guard (handle cfg ue0 81 facts).2.1 == .abnormal false
#guard (handle cfg ue0 82 facts).2.1 == .abnormal false
#guard (handle { cfg with access := .nonThreeGpp, supportsSliceBasedTngf := true } ue0 82
  { facts with usesTngf := true, tnan := some [9] }).2.2 == [.afterNewTnanDeleteIds]

/-! ## Regression tests for the V3 review findings -/

-- #72: the optional PLMN selection is only for a UE not registered over 3GPP access.
#guard (handle { cfg with access := .nonThreeGpp, plmnSearchOnCause72 := true }
  { ue0 with tg := { acc0 with state := .registered .normalService } } 72 facts).1.ntg.state == .deregistered .normalService

-- F5: #72 over non-3GPP access can enter PLMN-SEARCH (not replaced by LIMITED-SERVICE).
#guard (handle { cfg with access := .nonThreeGpp, plmnSearchOnCause72 := true } ue0 72 facts).1.ntg.state == .deregistered .plmnSearch
#guard (handle { cfg with access := .nonThreeGpp, supportsSliceBasedN3iwf := true, preferPlmnSearch := true } ue0 81
  { facts with usesN3iwf := true }).1.ntg.state == .deregistered .plmnSearch
-- F6: #12 in an SNPN stores the selected entry even without credentials-holder support.
#guard (handle cfg ueSnpn 12 facts).2.2 ==
  [.storeForbidden .tai5gsRegional [2] { accesses := [.threeGpp], subscriberEntry := true }]
-- F8: #76 from a CAG cell with a received list: LIMITED-SERVICE by default, PLMN-SEARCH when the lists say so.
def cagSearch : CagFacts := { received := some [1], fromCagCell := true, inHplmnOrEhplmn := true, entryExists := true, entryOnlyViaCag := true, authorizedCagId := false }
#guard (handle cfg ue0 76 { facts with cag := cagSearch }).1.tg.state == .deregistered .plmnSearch
#guard (handle { cfg with cagInAdditionAlways := false } ue0 76 { facts with cag := cagSearch }).1.tg.state == .deregistered .limitedService
-- F9: the AMF is not forced to include the CAG list, nor to use the Extended CAG IE.
#guard (plan { cagRestriction := true, ueSupportsCag := true, includeCagList := false }).map (·.cagIe) == some none
#guard (plan { cagRestriction := true, ueSupportsCag := true, ueSupportsExtendedCag := true, preferExtendedCag := false }).map (·.cagIe)
  == some (some .cagInformationList)
-- F14: satellite forbidden TAIs are stored regardless of the cause, also for an unknown cause.
#guard (handle cfg ue0 100 { facts with satelliteAccess := true, forbiddenRegional := some [[5]] }).2.2 ==
  [.storeForbidden .tai5gsRegional [5] {}]
-- F18: expiry of T3526 removes the S-NSSAI from the rejected NSSAI for the maximum number of UEs.
#guard onT3526Expiry [2] == [.removeMaxUesRejected [2]]

/-! ## Other values and the 5GMM layer -/

#guard (handle cfg ue0 111 facts) == (ue0, .abnormal true, [])
#guard (handle cfg ue0 99 { facts with emergencyRequest := true }).2.1 == .abnormal false
#guard (handle { cfg with counterToFive := false } ue0 95 facts).2.1 == .abnormal false
#guard (handle cfg ue0 100 facts) == (ue0, .abnormal false, [])
#guard (handle cfg ue0 10 facts).2.1 == .abnormal false
#guard (handle cfg ue0 10 { facts with wireline := .rgAun3 }).1.tg.state == .deregistered .normalService

def dec : Bytes → RejectFacts := fun ies => { facts with t3346 := if ies == [1] then some (.ticks 30) else none }

#guard (hook cfg dec ue0 22 [1]).2 == .handled
#guard (hook cfg dec ue0 22 [0]).2 == .abnormal false
#guard (hookActions cfg dec ue0 22 [1]) == [.stopT3346, .startT3346 (some 30), .stayInCellReselection]

/-! ## Inside the registration procedure (`Reg.ueHandle`) -/

def regCfg : Reg.Config :=
  { hooks := { request := fun u _ => ([], u, []), accept := fun u _ _ => u, reject := hook cfg dec },
    timers := fun _ => 10, access := .threeGpp, singleRegistrationNgRan := false,
    samePlmnBothAccesses := false, maxMinRetry := 3, minRetryTimer := 5, maxRetryTimer := 20 }

def tc : TCtx UeTimer := ⟨Timers.empty, 0⟩

def started := (send regCfg ue0 RegUe.init .initial).1

-- #22 with T3346: handled, the registration ends.
#guard (ueHandle regCfg tc started (.input (.inl (.reject 22 [1])))).2.2 == [.inr (.rejected 22)]
-- #100: abnormal case d: the attempt counter is incremented and T3511 started.
#guard (ueHandle regCfg tc started (.input (.inl (.reject 100 [])))).1.2.attempts == 1
-- #111: the counter is set to 5, T3502 is started.
#guard (ueHandle regCfg tc started (.input (.inl (.reject 111 [])))).1.2.attempts == 5
#guard (ueHandle regCfg tc started (.input (.inl (.reject 111 [])))).2.1.contains (.start .t3502 720) == false

-- #62 with neither an allowed nor a configured NSSAI: the TAI is stored as forbidden
-- without memorizing the slice reason
def f62d : RejectFacts := { facts with nssai := { allRejectedSomeRegArea := true } }
#guard (handle cfg ue0 62 f62d).2.2.contains (.storeForbidden .tai5gsRoaming [2] { accesses := [.threeGpp] })

-- The localized forbidden list is used only for an SNPN selected for localized services.
#guard (snpnForbid { supportsLocalizedServices := true } {} ueSnpn false [.threeGpp]).length == 1
#guard (snpnForbid { supportsLocalizedServices := true } { localizedSnpn := true } ueSnpn false [.threeGpp]).length == 2

end FiveGLean.TS24501.MM.Reg.RejectTests
