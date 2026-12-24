/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.DeregNetProofs

/-!
# Executable runs of the network-initiated de-registration

Toy values only: identities are one-byte strings and T3522 is ten ticks.
-/

namespace FiveGLean.TS24501.MM.Dereg.NetTests

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM
open FiveGLean.TS24501.MM.Reg.Reject FiveGLean.TS24501.MM.Dereg.Net

/-! ## The AMF -/

abbrev A := (amf 10).toMachine ExpiryOrder.canonical

def req0 : Request := { target := .threeGpp, reReg := false, cause := some 7 }

/-- Run a list of inputs from the initial state. -/
def run (is : List (TInput AmfIn)) : TState AmfDereg AmfTimer × List AmfOut :=
  A.run A.init is

-- Start: the request is sent, T3522 runs, 5GMM-DEREGISTERED-INITIATED for 3GPP access.
def s1 := A.step A.init (.input (.start req0))
#guard s1.2 = [.releasePduSessions .threeGpp, .removeFromMulticastMbs .threeGpp, .sendRequest req0]
#guard s1.1.st.tg = .deregisteredInitiated
#guard s1.1.st.ntg = .registered
#guard s1.1.timers.isRunning .t3522

-- T3522 expires four times: four retransmissions.
def tenTicks : List (TInput AmfIn) := TimedMachine.ticks 10
#guard (run ((.input (.start req0)) :: tenTicks)).2 ==
  [.releasePduSessions .threeGpp, .removeFromMulticastMbs .threeGpp, .sendRequest req0, .sendRequest req0]
#guard (run ((.input (.start req0)) :: (tenTicks ++ tenTicks ++ tenTicks ++ tenTicks))).2.length = 7
-- The fifth expiry aborts and enters 5GMM-DEREGISTERED.
def five := run ((.input (.start req0)) :: (tenTicks ++ tenTicks ++ tenTicks ++ tenTicks ++ tenTicks))
#guard five.2.getLast? = some (.aborted .threeGpp)
#guard five.1.st.pending = none
#guard five.1.st.tg = .deregistered
#guard !(five.1.timers.isRunning .t3522)
-- Nothing more after the abort.
#guard (run ((.input (.start req0)) :: (tenTicks ++ tenTicks ++ tenTicks ++ tenTicks ++ tenTicks ++ tenTicks))).2.length = 8

-- The DEREGISTRATION ACCEPT stops T3522 and enters 5GMM-DEREGISTERED.
def acc1 := run [.input (.start req0), .input .accept]
#guard acc1.2.getLast? = some (.completed .threeGpp)
#guard acc1.1.st.tg = .deregistered
#guard !(acc1.1.timers.isRunning .t3522)

-- Both accesses.
def reqB : Request := { target := .both, reReg := true }
#guard (run [.input (.start reqB), .input .accept]).1.st.ntg = .deregistered
#guard (run [.input (.start reqB)]).1.st.ntg = .deregisteredInitiated

-- Lower layer failure aborts.
#guard (run [.input (.start req0), .input .lowerLayerFailure]).2.getLast? = some (.aborted .threeGpp)

-- Collision with a UE-initiated de-registration with switch off: same access, both completed.
#guard (run [.input (.start req0), .input (.ueDeregistration true .threeGpp false)]).2.getLast? = some .bothCompleted
-- Different access: UE initiated completed, network procedure continues.
#guard (run [.input (.start req0), .input (.ueDeregistration true .nonThreeGpp false)]).2.getLast? = some .ueInitiatedCompleted
#guard (run [.input (.start req0), .input (.ueDeregistration true .nonThreeGpp false)]).1.st.pending.isSome
-- Request for both accesses, UE for 3GPP: re-initiate for non-3GPP.
def reqBoth : Request := { target := .both, reReg := false, cause := some 7 }
#guard (run [.input (.start reqBoth), .input (.ueDeregistration true .threeGpp true)]).2.getLast?
  = some (.sendRequest { reqBoth with target := .nonThreeGpp })
#guard (run [.input (.start reqBoth), .input (.ueDeregistration true .threeGpp false)]).1.st.pending = none
-- Without switch off: a DEREGISTRATION ACCEPT.
#guard (run [.input (.start req0), .input (.ueDeregistration false .threeGpp false)]).2.getLast? = some .sendAccept

-- Initial registration aborts the procedure; mobility registration is ignored for #7 ...
#guard (run [.input (.start req0), .input (.registration .initialOrEmergency .threeGpp)]).2.getLast? = some .abortedProceedRegistration
#guard (run [.input (.start req0), .input (.registration .mobilityOrPeriodic .threeGpp)]).2.getLast? = some .progressDeregistration
#guard (run [.input (.start req0), .input (.registration .mobilityOrPeriodic .threeGpp)]).1.st.pending.isSome
-- ... but aborts it for #11 (and the registration is progressed).
def req11 : Request := { target := .threeGpp, reReg := false, cause := some 11 }
#guard (run [.input (.start req11), .input (.registration .mobilityOrPeriodic .threeGpp)]).2.getLast? = some .abortedProceedRegistration
#guard (run [.input (.start req11), .input (.registration .mobilityOrPeriodic .threeGpp)]).1.st.pending = none
-- Registration over the other access: both progressed.
#guard (run [.input (.start req0), .input (.registration .initialOrEmergency .nonThreeGpp)]).2.getLast? = some .progressBoth
-- Service request: the de-registration is progressed.
#guard (run [.input (.start req0), .input (.serviceRequest .threeGpp)]).2.getLast? = some .progressDeregistration

/-! ## The content of the request -/

#guard (plan { trigger := .nsaa true, extendedRejectedNssai := true }).map (·.nssaiIe) = some (some .extendedRejectedNssai)
#guard (plan { trigger := .nsaa true, extendedRejectedNssai := true }).map (·.mappedSnssai) = some true
#guard (plan { trigger := .nsaa true }).map (·.nssaiIe) = some (some .rejectedNssai)
#guard (plan { trigger := .nsaa true }).map (·.req.cause) = some (some 62)
#guard (plan { trigger := .mbsac true }).isNone
#guard (plan { trigger := .mbsac true, extendedRejectedNssai := true }).map (·.req.cause) = some (some 62)
#guard (plan { trigger := .cag true true 7 }).map (·.req.cause) = some (some 76)
#guard (plan { trigger := .cag true true 7 }).map (·.cagIe) = some (some .cagInformationList)
#guard (plan { trigger := .cag false true 76 }).map (·.req.cause) = some (some 7)
#guard (plan { trigger := .cag false true 11 }).map (·.req.cause) = some (some 11)
#guard (plan { trigger := .notAllowedAtLocation }).map (·.req.cause) = some (some 78)
#guard (plan { trigger := .accessTechControl, target := .both }).map (·.req.target) = some .threeGpp
#guard (plan { trigger := .accessTechControl }).map (·.req.cause) = some (some 15)
#guard (plan { trigger := .uas }).map (·.req.cause) = some (some 79)
#guard (plan { trigger := .disaster true true }).map (·.req.cause) = some (some 11)
#guard (plan { trigger := .disaster false true }).map (·.req.cause) = some (some 13)
-- IAB: cause #36 only, no re-registration (the UE would ignore the cause).
#guard (plan { trigger := .iab }).map (·.req.reReg) = some false
#guard (plan { trigger := .iab }).map (·.req.cause) = some (some 36)
-- MBSR no longer allowed: re-registration required iff the UE may operate as a UE.
#guard (plan { trigger := .mbsrNotAllowed true }).map (·.req.reReg) = some true
#guard (plan { trigger := .mbsrNotAllowed false }).map (·.req.reReg) = some false
#guard (plan { trigger := .mbsrAllowed }).map (·.req.reReg) = some true
-- Satellite TAIs: at least one Forbidden TAI IE.
#guard (plan { trigger := .satelliteTais .roaming 15 }).map (fun p => (p.forbiddenRoaming, p.forbiddenRegional)) = some (true, false)
#guard (plan { trigger := .satelliteTais .regional 15 }).map (fun p => (p.forbiddenRoaming, p.forbiddenRegional)) = some (false, true)
#guard (plan { trigger := .satelliteTais .both 15 }).map (fun p => (p.forbiddenRoaming, p.forbiddenRegional)) = some (true, true)
-- Extended CAG IE is optional (NOTE 2).
#guard (plan { trigger := .cag true true 7, extendedCag := true, preferExtendedCag := false }).map (·.cagIe) = some (some .cagInformationList)
#guard (plan { trigger := .uas, target := .both, samePlmnBothAccesses := false }).isNone

/-! ## The UE -/

def acc0 : AccessData :=
  { state := .registered .normalService, updateStatus := .updated, guti := some [7],
    taiList := [[1]], lastVisitedTai := some [1], store := Store.empty }

def ue0 : UeMm :=
  { tg := acc0, ntg := { acc0 with state := .deregistered .normalService }, net := .plmn,
    ePlmns := [[9]], eSnpns := [], usimValid3gpp := true, usimValidNon3gpp := true,
    usimValidNonEps := true, entryValid3gpp := true, entryValidNon3gpp := true, counters := {},
    counterMax := 3, registrationAttempts := 4, serviceRequestAttempts := 0, suci := some [5],
    forbiddenOnboarding := [], servingNet := [0x21] }

def cfg : DConfig := {}

def facts (c : Option Nat) : DFacts := { currentTai := [2], cause := c }

/-- Handle a request for 3GPP access without re-registration. -/
def h (cfg : DConfig) (c : Nat) (f : DFacts := facts (some c)) := ueHandle cfg f ue0

-- The DEREGISTRATION ACCEPT is always sent.
#guard (h cfg 7).2.contains .sendAccept
#guard (h cfg 200).2.contains .sendAccept
#guard (ueHandle cfg { facts none with reReg := true } ue0).2.contains .sendAccept
#guard (ueHandle cfg (facts none) ue0).2.contains .sendAccept

-- Re-registration required: the cause is ignored; local release, timers, re-registration.
def fre : DFacts := { facts (some 7) with reReg := true, pduOn3gpp := true, pduMulticast := true, maBoth := true }
#guard (ueHandle cfg fre ue0).2 ==
  [.localReleasePdu .threeGpp, .maReleaseUserPlane .threeGpp, .leaveMulticast,
   .stopTimer .t3346, .stopTimer .t3396, .stopTimer .t3584, .stopTimer .t3585, .stopTimer .backoff5gsm,
   .sendAccept, .deleteRejectedNssai,
   .afterReleaseInitialRegistration [.threeGpp], .reestablishPdu .threeGpp, .reestablishMa .threeGpp]
#guard (ueHandle cfg fre ue0).1.tg.state == .deregistered .normalService
#guard (ueHandle cfg fre ue0).1.tg.updateStatus == .updated
#guard (ueHandle cfg fre ue0).1.tg.guti == some [7]
#guard (ueHandle cfg { fre with tsorCmStopped := true } ue0).2.contains .afterReleaseHigherPriorityPlmn
#guard (ueHandle { cfg with singleRegistration := true } fre ue0).2.contains (.stopTimer .backoffEsm)
-- Both accesses: only the four timers.
#guard !((ueHandle { cfg with singleRegistration := true } { fre with target := .both } ue0).2.contains (.stopTimer .backoff5gsm))
#guard !((ueHandle { cfg with singleRegistration := true } { fre with target := .both } ue0).2.contains (.stopTimer .backoffEsm))
-- MA re-establishment per access.
#guard !((ueHandle cfg { fre with maBoth := false, maNon3gppOnly := true } ue0).2.contains (.reestablishMa .threeGpp))
#guard (ueHandle cfg { fre with target := .nonThreeGpp, maBoth := false, maPdnAndNon3gpp := true } ue0).2.contains (.reestablishMa .nonThreeGpp)
-- No multicast leave for non-3GPP access only.
#guard !((ueHandle cfg { fre with target := .nonThreeGpp } ue0).2.contains .leaveMulticast)
-- Non-3GPP access: initial registration over non-3GPP access, no 5GSM back-off timers.
#guard (ueHandle cfg { fre with target := .nonThreeGpp, pduOnNon3gpp := true, maBoth := false, pduMulticast := false } ue0).2.contains (.afterReleaseInitialRegistration [.nonThreeGpp])
#guard !((ueHandle cfg { fre with target := .nonThreeGpp } ue0).2.contains (.stopTimer .backoff5gsm))
#guard (ueHandle cfg { fre with target := .nonThreeGpp } ue0).1.ntg.state == .deregistered .normalService
#guard (ueHandle cfg { fre with target := .nonThreeGpp } ue0).1.tg.state == .registered .normalService
-- Both accesses.
#guard (ueHandle cfg { fre with target := .both } ue0).2.contains (.afterReleaseInitialRegistration [.threeGpp, .nonThreeGpp])
-- Both accesses: the MA PDU session is released whole over each access.
#guard (ueHandle cfg { fre with target := .both } ue0).2.contains (.maReleaseSession .threeGpp)
#guard (ueHandle cfg { fre with target := .both } ue0).2.contains (.maReleaseSession .nonThreeGpp)
#guard !((ueHandle cfg { fre with target := .both } ue0).2.contains (.maReleaseUserPlane .threeGpp))
#guard !((ueHandle cfg { fre with target := .both, maBoth := false, ma3gppOnly := true } ue0).2.contains (.maReleaseSession .nonThreeGpp))
-- Rejected NSSAI of the request and the 5G-RG.
#guard (ueHandle cfg { fre with forRg := true } ue0).2.contains .deleteAun3Contexts
#guard (ueHandle { cfg with access := .nonThreeGpp } { fre with forRg := true, target := .nonThreeGpp } ue0).2.contains .deleteAun3Contexts
#guard !((ueHandle cfg fre ue0).2.contains .deleteAun3Contexts)

-- #3 and #6: invalid USIM, NO-SUPI, equivalent PLMNs deleted; #7: kept.
#guard (h cfg 3).1.usimValid3gpp == false
#guard (h cfg 3).1.tg.state == .deregistered .noSupi
#guard (h cfg 3).1.tg.updateStatus == .roamingNotAllowed
#guard (h cfg 3).1.ePlmns == []
#guard (h cfg 6).1.ePlmns == []
#guard (h cfg 7).1.ePlmns == [[9]]
#guard (h cfg 7).1.tg.guti == none
#guard (h cfg 7).1.usimValid3gpp == false
#guard (h { cfg with singleRegistration := true } 6).2.contains (.emmDetach 6)
#guard !((h cfg 6).2.contains (.emmDetach 6))
#guard (h { cfg with singleRegistration := true } 3).1.usimValidNonEps == false
#guard (h { cfg with singleRegistration := true } 7).1.usimValidNonEps == true
-- Request for non-3GPP access only: no EMM handling.
#guard !((h { cfg with singleRegistration := true } 3 { facts (some 3) with target := .nonThreeGpp }).2.contains (.emmDetach 3))
-- Onboarding SNPN.
def ueOnb : UeMm := { ue0 with net := .snpn true false }
#guard (ueHandle cfg (facts (some 3)) ueOnb).1.forbiddenOnboarding == [[0x21]]
#guard (ueHandle cfg (facts (some 3)) ueOnb).1.registrationAttempts == 0

-- #11
#guard (h cfg 11).1.tg.state == .deregistered .plmnSearch
#guard (h cfg 11).1.registrationAttempts == 0
#guard (h cfg 11).2.contains (.ue (.storeForbidden .forbiddenPlmn [0x21] {}))
#guard (h cfg 11).2.contains (.ue .plmnSelection)
#guard (h { cfg with t3245Configured := true } 11).2.contains (.ue .startT3245)
#guard (h cfg 11 { facts (some 11) with disasterReturnWait := some [5] }).2 |>.contains (.storeDisasterReturnWait [5]) |> (· == false)
#guard (h { cfg with supportsMint := true } 11 { facts (some 11) with disasterReturnWait := some [5] }).2.contains (.storeDisasterReturnWait [5])
#guard (h { cfg with access := .nonThreeGpp } 11 { facts (some 11) with target := .nonThreeGpp }).1.ntg.state == .deregistered .limitedService
-- #11 from an SNPN cell in SNPN access operation mode is abnormal: T3502 started.
def ueSnpn : UeMm := { ue0 with net := .snpn false false, eSnpns := [[8]] }
#guard (ueHandle cfg { facts (some 11) with cellSnpn := true } ueSnpn).2.contains .startT3502

-- #12, #13, #15
#guard (h cfg 12).1.tg.state == .deregistered .limitedService
#guard (h cfg 12).1.tg.guti == none
#guard (h cfg 12 { facts (some 12) with samePlmnBothAccesses := true }).1.tg.guti == some [7]
#guard (h cfg 12).2.contains (.ue (.storeForbidden .tai5gsRegional [2] { accesses := [.threeGpp] }))
#guard !((h cfg 12 { facts (some 12) with forbiddenRegional := some [[3]] }).2.contains (.ue (.storeForbidden .tai5gsRegional [2] { accesses := [.threeGpp] })))
#guard (h cfg 13).1.ePlmns == []
#guard (h cfg 13 { facts (some 13) with samePlmnBothAccesses := true }).1.ePlmns == [[9]]
#guard (h cfg 13).2.contains (.ue (.storeForbidden .tai5gsRoaming [2] { accesses := [.threeGpp] }))
#guard (h cfg 13).1.tg.state == .deregistered .plmnSearch
#guard (h { cfg with access := .nonThreeGpp } 13 { facts (some 13) with target := .nonThreeGpp }).1.ntg.state == .deregistered .limitedService
#guard (h { cfg with supportsMint := true } 13 { facts (some 13) with disasterReturnWait := some [5], amfPlmnAllowable := true }).2.contains (.storeDisasterReturnWait [5])
#guard !((h { cfg with supportsMint := true } 13 { facts (some 13) with disasterReturnWait := some [5] }).2.contains (.storeDisasterReturnWait [5]))
#guard (h cfg 15).2.contains (.ue .searchSuitableCell)
#guard (h cfg 15 { facts (some 15) with accessTechControl := some [1] }).2.contains (.ue (.storeForbidden .plmnAccessTechRestrictions [0x21] { accessTechControl := some [1] }))
#guard !((h cfg 15 { facts (some 15) with accessTechControl := some [1] }).2.contains (.ue (.storeForbidden .tai5gsRoaming [2] { accesses := [.threeGpp] })))
-- #15 received over non-3GPP access for non-3GPP only: abnormal (T3502).
#guard (h { cfg with access := .nonThreeGpp } 15 { facts (some 15) with target := .nonThreeGpp }).2.contains .startT3502

-- #22
#guard (h cfg 22).2.contains .startT3502
#guard (h cfg 22 { facts (some 22) with t3346 := some (.ticks 0) }).2.contains .startT3502
#guard (h cfg 22 { facts (some 22) with t3346 := some .deactivated }).2.contains .startT3502
def f22 : DFacts := { facts (some 22) with t3346 := some (.ticks 60) }
#guard (h cfg 22 f22).2.contains (.ue (.startT3346 (some 60)))
#guard (h cfg 22 f22).2.contains (.ue .stopT3346)
#guard (h cfg 22 f22).1.tg.updateStatus == .notUpdated
#guard (h cfg 22 f22).1.tg.state == .deregistered .attemptingRegistration
#guard (h cfg 22 f22).1.registrationAttempts == 0
#guard (h { cfg with singleRegistration := true } 22 f22).2.contains (.ue (.emm .eu2Deregistered))

-- #27
#guard (h cfg 27).1.tg.state == .deregistered .limitedService
#guard (h cfg 27).2.contains (.ue (.disableN1 .threeGpp))
#guard (h cfg 27).2.contains (.ue (.disableN1 .nonThreeGpp))
#guard (h { cfg with singleRegistration := true } 27).2.contains (.ue (.emm .eu3Deregistered))

-- #36: IAB-node only
#guard (h cfg 36).2.contains .startT3502
#guard (h { cfg with iabNode := true } 36).1.tg.state == .deregistered .plmnSearch
#guard (h { cfg with iabNode := true } 36).1.ePlmns == []
#guard (h { cfg with iabNode := true } 36).2.contains (.ue (.storeForbidden .forbiddenPlmn [0x21] {}))
#guard (h { cfg with iabNode := true, access := .nonThreeGpp } 36).2.contains .startT3502

-- #62
def f62 : DFacts := { facts (some 62) with
  rejectedNssai := [{ snssai := [1], cause := .notAvailableInPlmnOrSnpn }, { snssai := [2], cause := .maxUesReached, backoff := some (.ticks 30) }] }
#guard (h cfg 62 f62).1.tg.updateStatus == .notUpdated
#guard (h cfg 62 f62).1.tg.state == .deregistered .normalService
#guard (h { cfg with preferPlmnSearch := true } 62 f62).1.tg.state == .deregistered .plmnSearch
#guard (h cfg 62 f62).2.contains (.ue (.storeRejectedNssai .notAvailableInPlmnOrSnpn [[1]]))
#guard (h cfg 62 f62).2.contains (.ue (.startT3526 [2] 30))
#guard (h cfg 62 f62).2.contains .deleteRejectedNssai
-- The rejected NSSAI is stored whatever the cause.
#guard (h cfg 7 { f62 with cause := some 7 }).2.contains (.ue (.storeRejectedNssai .notAvailableInPlmnOrSnpn [[1]]))
#guard (ueHandle cfg { f62 with reReg := true } ue0).2.contains (.ue (.storeRejectedNssai .notAvailableInPlmnOrSnpn [[1]]))

-- #72
def f72 : DFacts := { facts (some 72) with target := .nonThreeGpp, registeredNon3gpp := true }
#guard (h { cfg with access := .nonThreeGpp } 72 f72).1.ntg.state == .deregistered .normalService
#guard (h { cfg with access := .nonThreeGpp } 72 f72).1.ntg.updateStatus == .roamingNotAllowed
#guard (h { cfg with access := .nonThreeGpp } 72 f72).1.tg.updateStatus == .updated
#guard (h { cfg with access := .nonThreeGpp } 72 f72).2.contains (.ue (.disableN1 .nonThreeGpp))
#guard (h cfg 72 { f72 with samePlmnBothAccesses := true }).2.contains (.ue (.disableN1 .nonThreeGpp))
#guard (h cfg 72).2.contains .startT3502
#guard !((h cfg 11 { facts (some 11) with disasterReturnWait := some [5] }).2.contains (.storeDisasterReturnWait [5]))

-- #74, #75: SNPN only
def fS : DFacts := { facts (some 74) with cellSnpn := true }
#guard (ueHandle cfg fS ueSnpn).1.tg.state == .deregistered .plmnSearch
#guard (ueHandle cfg fS ueSnpn).1.eSnpns == []
#guard (ueHandle cfg fS ueSnpn).1.tg.updateStatus == .roamingNotAllowed
#guard (ueHandle cfg fS ueSnpn).2.contains (.ue (.storeForbidden .snpnTemporary [0x21] { accesses := [.threeGpp], subscriberEntry := true }))
#guard (ueHandle cfg fS ue0).2.contains .startT3502
#guard (ueHandle cfg { fS with cause := some 75 } ueSnpn).2.contains .startT3502
#guard (ueHandle cfg { fS with cause := some 75, snpnGloballyUnique := true } ueSnpn).2.contains (.ue (.storeForbidden .snpnPermanent [0x21] { accesses := [.threeGpp], subscriberEntry := true }))

-- #76
#guard (h cfg 76).1.tg.updateStatus == .roamingNotAllowed
#guard (h cfg 76).1.tg.state == .deregistered .plmnSearch
#guard (h cfg 76 { facts (some 76) with cag := { authorizedCagId := true } }).1.tg.state == .deregistered .limitedService
#guard (h cfg 76 { facts (some 76) with cag := { fromCagCell := true, received := some [4], inHplmnOrEhplmn := true, entryExists := true } }).2.contains (.ue (.cagReplaceList [4]))
#guard (h { cfg with access := .nonThreeGpp } 76 { facts (some 76) with target := .nonThreeGpp }).2.contains .startT3502
#guard (h { cfg with singleRegistration := true } 76).2.contains (.ue (.emm .eu3StatusDeregistered))

-- #77, #78, #79, #93
#guard (h cfg 77).2.contains .startT3502
#guard (h cfg 77 { facts (some 77) with wireline := .rgCrg }).2.contains (.ue .clause5_3_23)
#guard (h cfg 78).2.contains .startT3502
#guard (h cfg 78 { facts (some 78) with satelliteFeaturesCell := true, satelliteAccess := true, location := some [9] }).2.contains (.ue (.storeForbidden .plmnNotAllowedAtLocation [0x21] { location := some [9] }))
#guard (h cfg 78 { facts (some 78) with satelliteFeaturesCell := true }).1.tg.state == .deregistered .plmnSearch
#guard (h cfg 79).2.contains .startT3502
#guard (h { cfg with supportsUas := true } 79).1.tg.state == .deregistered .normalService
#guard (h { cfg with supportsUas := true } 79).2.contains (.ue .suppressUavId)
#guard (h cfg 93).1.tg.state == .deregistered .plmnSearch
#guard (h cfg 93).2.contains (.ue .plmnSelection)
#guard (ueHandle cfg { facts (some 93) with cellSnpn := true } ueSnpn).2.contains .startT3502

-- Abnormal case b: no cause IE, or an unlisted cause.
#guard (h cfg 10).1.tg.updateStatus == .notUpdated
#guard (h cfg 10).1.tg.taiList == []
#guard (h cfg 10).1.tg.lastVisitedTai == none
#guard (h cfg 10).1.tg.guti == none
#guard (h cfg 10).1.ePlmns == []
#guard (h cfg 10).2.contains .startT3502
#guard (h cfg 10).1.tg.state == .deregistered .attemptingRegistration
#guard (h { cfg with supportsS1 := false, abnormalPlmnSearch := true } 10).1.tg.state == .deregistered .plmnSearch
#guard (h { cfg with supportsS1 := true, abnormalPlmnSearch := true } 10).1.tg.state == .deregistered .attemptingRegistration
#guard (ueHandle cfg (facts none) ue0).1.tg.updateStatus == .notUpdated
#guard (h cfg 10 { facts (some 10) with samePlmnBothAccesses := true }).1.tg.guti == some [7]
-- Single-registration mode.
#guard (h { cfg with singleRegistration := true } 10).2.contains .selectEutra
#guard (h { cfg with singleRegistration := true } 10).2.contains .emmAbnormal
#guard (h { cfg with singleRegistration := true } 10).1.tg.state == .deregistered .normalService
#guard (h { cfg with singleRegistration := true, singleRegSelectEutra := false } 10).1.tg.state == .deregistered .plmnSearch
#guard !((h { cfg with singleRegistration := true } 10 { facts (some 10) with target := .nonThreeGpp }).2.contains .selectEutra)
-- The 5GMM cause is ignored for re-registration required, also an unlisted cause.
#guard (ueHandle cfg { fre with cause := some 10 } ue0).2 == (ueHandle cfg { fre with cause := none } ue0).2

-- Satellite access: forbidden TAIs are stored whatever the cause.
def fSat : DFacts := { facts (some 7) with satelliteAccess := true, forbiddenRoaming := some [[3], [4]], forbiddenRegional := some [[5]], belongsToServing := fun t => t != [4] }
#guard (h cfg 7 fSat).2.contains (.ue (.storeForbidden .tai5gsRoaming [3] {}))
#guard !((h cfg 7 fSat).2.contains (.ue (.storeForbidden .tai5gsRoaming [4] {})))
#guard (h cfg 7 fSat).2.contains (.ue (.storeForbidden .tai5gsRegional [5] {}))

/-! ## Review fixes -/

-- #72 deletes the 5G-GUTI and ngKSI unconditionally.
#guard (h { cfg with access := .nonThreeGpp } 72 { f72 with samePlmnBothAccesses := true }).1.ntg.guti == none
-- #72: only 3GPP-received for 3GPP only is abnormal; other non-applicable cases do nothing.
#guard (ueHandle { cfg with access := .nonThreeGpp } { f72 with registeredNon3gpp := false } ue0).1.ntg.updateStatus == .updated
#guard (ueHandle cfg { f72 with target := .threeGpp } ue0).2.contains .startT3502
-- Rejected NSSAI: stored before the deletion on sending the ACCEPT.
def f62b : DFacts := { facts (some 62) with rejectedNssai := [{ snssai := [1], cause := .notAvailableInPlmnOrSnpn }] }
#guard ((ueHandle cfg f62b ue0).2.findIdx? (· == .deleteRejectedNssai)).getD 0 > ((ueHandle cfg f62b ue0).2.findIdx? (· == .sendAccept)).getD 99
-- #74 and #75: no handling for the other access.
#guard (ueHandle { cfg with supportsOtherAccess := true } fS ueSnpn).1.ntg.updateStatus == .updated
-- #74: PLMN-SEARCH and SNPN selection also over non-3GPP access.
#guard (ueHandle { cfg with access := .nonThreeGpp } { fS with target := .nonThreeGpp } ueSnpn).2.contains (.ue .snpnSelection)
-- #36 in an SNPN keeps the list of equivalent SNPNs.
#guard (ueHandle { cfg with iabNode := true } { facts (some 36) with cellSnpn := true } ueSnpn).1.eSnpns == [[8]]
-- #62 with an allowed or configured NSSAI: no store-TAI / LIMITED-SERVICE behaviour.
def f62c : DFacts := { facts (some 62) with nssai := { hasAllowedOrConfigured := true, allRejectedSomeRegArea := true } }
#guard !((ueHandle cfg f62c ue0).2.contains (.ue (.searchSuitableCell)))
#guard (ueHandle cfg f62c ue0).1.tg.state != .deregistered .limitedService
-- #62, all rejected for the registration area: every TAI of the registration area is
-- stored, not only the current one.
def f62a : DFacts := { facts (some 62) with nssai := { allRejectedSomeRegArea := true } }
def ueArea : UeMm := ue0.modAcc .threeGpp fun d => { d with taiList := [[2], [3]] }
#guard (ueHandle cfg f62a ueArea).2.contains (.ue (.storeForbidden .tai5gsRoaming [3] { accesses := [.threeGpp], memorizeNssaiRegArea := true }))
-- No integrity-check condition in the DEREGISTRATION REQUEST handling.
#guard (ueHandle cfg { f62c with nssai := { allRejectedSomeRegArea := true }, integrityChecked := false } ue0).2.contains (.ue (.searchSuitableCell))

end FiveGLean.TS24501.MM.Dereg.NetTests
