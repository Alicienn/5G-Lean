/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.MiscProofs

/-!
# Executable runs of clauses 5.3.10 to 5.3.19A (toy values)
-/

namespace FiveGLean.TS24501.MM.Misc.Tests

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM

-- restart rule
#guard resume 100 (some 30) == .restart 70
#guard resume 100 (some 100) == .expired
#guard resume 100 (some 500) == .expired
#guard resume 100 none == .restart 100
#guard switchOn (PTimer.start 50) false (some 1) == none
#guard switchOn {} true (some 1) == none
#guard PTimer.tick (PTimer.start 2) == (PTimer.start 1, false)
#guard PTimer.tick (PTimer.start 1) == ({}, true)

-- 5.3.10, 5.3.11
#guard dnnCongestionControl true
#guard !dnnCongestionControl false
#guard snssaiCongestionControl false false true false
#guard !snssaiCongestionControl false true true false
#guard !snssaiCongestionControl false false true true

-- 5.3.12
def plmnA : NetId := { mcc := 1, id := [1, 1] }
def plmnB : NetId := { mcc := 1, id := [1, 2] }
def plmnC : NetId := { mcc := 2, id := [2, 1] }
def n1 : Bytes := [1]
def n2 : Bytes := [2]
#guard (onAccept3gpp false plmnA {} { localIe := some [n1], extIe := some { onlyPlmn := false, numbers := [n2] } }).2 == (some [n1], some [n2])
def stA : Em := (onAccept3gpp false plmnA {} { localIe := some [n1], extIe := some { onlyPlmn := false, numbers := [n2] } }).1
#guard stA.loc == [n1] && stA.ext == [n2]
-- replaced on receipt
#guard (onAccept3gpp false plmnA stA { localIe := some [n2] }).1.loc == [n2]
-- absent: kept in the same country, extended list kept on same net
#guard (onAccept3gpp false plmnA stA {}).1 == stA
-- absent, other PLMN same country, EENLV country: kept
#guard (onAccept3gpp false plmnB stA {}).1.ext == [n2]
-- absent, other country: both deleted
#guard (onAccept3gpp false plmnC stA {}).1.loc == [] && (onAccept3gpp false plmnC stA {}).1.ext == []
-- EENLV only in the PLMN, other PLMN: extended list deleted, local kept
def stOnly : Em := (onAccept3gpp false plmnA {} { localIe := some [n1], extIe := some { onlyPlmn := true, numbers := [n2] } }).1
#guard (onAccept3gpp false plmnB stOnly {}).1.ext == [] && (onAccept3gpp false plmnB stOnly {}).1.loc == [n1]
-- SNPN: valid only in the SNPN regardless of EENLV
#guard (onAccept3gpp true plmnA {} { extIe := some { onlyPlmn := false, numbers := [n2] } }).1.extOnlyNet
-- capacities
#guard (onAccept3gpp false plmnA {} { localIe := some ((List.range 12).map fun i => [i.toUInt8]) }).1.loc.length == 10
#guard (onAccept3gpp false plmnA {} { extIe := some { onlyPlmn := false, numbers := (List.range 25).map fun i => [i.toUInt8] } }).1.ext.length == 20
#guard emOnSwitchOffOrUsimRemoved stA == {}
-- AMF
#guard (amfEmergencyIes true (some [n1]) (some [n2])).localIe == none
#guard (amfEmergencyIes true none (some [n2]) false).extIe == some { onlyPlmn := true, numbers := [n2] }
#guard (amfEmergencyIes false (some [n1]) (some [n2]) false).localIe == some [n1]

-- 5.3.12A
def ctx : NonCtx := { country := some 1, reg3gpp := false, notRegisteredIn3gppInCountry := true }
#guard (onAcceptNon3gpp false ctx plmnA {} { localIe := some [n1] }).loc == [n1]
#guard (onAcceptNon3gpp false { ctx with notRegisteredIn3gppInCountry := false } plmnA {} { localIe := some [n1] }).loc == []
#guard (onAcceptNon3gpp false { ctx with country := some 2 } plmnA {} { localIe := some [n1] }).loc == []
-- a list received via 3GPP is kept against non-3GPP accepts
#guard (onAcceptNon3gpp false { ctx with reg3gpp := true, notRegisteredIn3gppInCountry := false } plmnA stA { localIe := some [n2] }).loc == [n1]
-- replaced when the stored one came via non-3GPP
def stN : Em := onAcceptNon3gpp false ctx plmnA {} { localIe := some [n1], extIe := some { onlyPlmn := true, numbers := [n2] } }
#guard (onAcceptNon3gpp false { ctx with notRegisteredIn3gppInCountry := false } plmnA stN { localIe := some [n2] }).loc == [n2]
-- other PLMN, EENLV only PLMN, no 3GPP: replaced / discarded
#guard (onAcceptNon3gpp false { ctx with notRegisteredIn3gppInCountry := false, country := none } plmnB stN { extIe := some { onlyPlmn := true, numbers := [n1] } }).ext == [n1]
#guard (onAcceptNon3gpp false { ctx with notRegisteredIn3gppInCountry := false, country := none } plmnB stN {}).ext == []
#guard (onAcceptNon3gpp false { ctx with notRegisteredIn3gppInCountry := false, country := none, reg3gpp := true } plmnB stN {}).ext == [n2]

-- 5.3.13
def k0 : Scope := ([], [])
def ta (i : UInt8) : Tai := [i]
def fs0 : ForbStore := {}
#guard scopeKey false [1] [2] == ([], [])
#guard scopeKey true [1] [2] == ([1], [2])
def fs1 : ForbStore := (fs0.add .threeGpp k0 .roaming (ta 1)).add .threeGpp k0 .roaming (ta 2)
#guard (fs1.get .threeGpp k0).roaming == [ta 1, ta 2]
-- oldest deleted when full
def fsFull : ForbStore := ((List.range 40).map (fun i => ta (UInt8.ofNat (i + 1)))).foldl (fun acc t => acc.add .threeGpp k0 .roaming t) fs0
#guard (fsFull.get .threeGpp k0).roaming.length == 40
#guard ((fsFull.add .threeGpp k0 .roaming (ta 100)).get .threeGpp k0).roaming.length == 40
#guard ((fsFull.add .threeGpp k0 .roaming (ta 100)).get .threeGpp k0).roaming.head? == some (ta 2)
-- every list accommodates at least 40 TAIs
#guard ({ cap := 50 } : ForbStore).cap == 50
-- access types independent
#guard (fs1.get .nonThreeGpp k0).roaming == []
-- removal on allowed TAI
#guard ((onAllowedTais fs1 false [] [] false [ta 1]).get .threeGpp k0).roaming == [ta 2]
#guard ((onAllowedTais fs1 false [] [] true [ta 1]).get .threeGpp k0).roaming == [ta 1, ta 2]
#guard ((onAllowedTais (fs1.add .threeGpp ([1], [2]) .regional (ta 5)) true [1] [2] false [ta 5]).get .threeGpp ([1], [2])).regional == []
-- causes
#guard causeList .threeGpp 12 == some .regional
#guard causeList .threeGpp 13 == some .roaming
#guard causeList .threeGpp 62 == some .roaming
#guard causeList .nonThreeGpp 15 == none
#guard causeList .threeGpp 11 == none
#guard ((onCause fs0 .threeGpp k0 12 (ta 7)).get .threeGpp k0).regional == [ta 7]
#guard ((onCause fs0 .nonThreeGpp k0 62 (ta 7)).get .nonThreeGpp k0) == {}
#guard ((onEpsBearerWithSnssai true false fs1 k0 (ta 1)).get .threeGpp k0).roaming == [ta 2]
#guard (onEpsBearerWithSnssai false false fs1 k0 (ta 1)) == fs1
#guard (onEpsBearerWithSnssai true true fs1 k0 (ta 1)) == fs1
-- TAIs of a forbidden-TA IE: only serving or equivalent PLMNs
#guard ((onForbiddenIe fs0 k0 .roaming [[1]] (fun t => t.take 1) [[1, 5], [2, 6], [1, 7]]).get .threeGpp k0).roaming == [[1, 5], [1, 7]]
-- erase
#guard forbErase .periodic fs1 == {}
def fsTwo : ForbStore := fs1.add .threeGpp ([1], [2]) .roaming (ta 9) |>.add .threeGpp ([1], [3]) .roaming (ta 8) |>.add .nonThreeGpp ([4], [2]) .roaming (ta 7)
#guard (forbErase (.subscriberEntryUpdated [1] (some [2])) fsTwo).get .threeGpp ([1], [2]) == {}
#guard ((forbErase (.subscriberEntryUpdated [1] (some [2])) fsTwo).get .threeGpp ([1], [3])).roaming == [ta 8]
#guard ((forbErase (.subscriberEntryUpdated [1] none) fsTwo).get .threeGpp ([1], [3])) == {}
#guard ((forbErase (.subscriberEntryUpdated [1] none) fsTwo).get .nonThreeGpp ([4], [2])).roaming == [ta 7]
#guard ((forbErase (.subscriberEntryUpdated [1] none) fsTwo).get .threeGpp k0).roaming == [ta 1, ta 2]
#guard periodicEraseDue 12 12 && !periodicEraseDue 12 11 && !periodicEraseDue 30 40
#guard toggleSnpnMode true { forbiddenPlmn := [n1] } == { forbiddenPlmn := [n1] }

-- 5.3.14
#guard eqAfterRegistration n1 (some [n2, n1]) == [n1, n2]
#guard eqAfterRegistration n1 none == []
#guard (eqAfterRegistration n1 (some ((List.range 30).map fun i => [(i + 10).toUInt8]))).length == 16
#guard equivalentPlmn [n1, n2] n1 n2 && !equivalentPlmn [n1] n1 n2 && equivalentPlmn [] n2 n2
#guard eqOnSwitchOff { tg := [n1] } == { tg := [n1] }
#guard eqDelete { tg := [n1], ntg := [n2] } .usimRemoved == {}
#guard eqDelete { tg := [n1], ntg := [n2] } (.emergencyDeregistered .threeGpp) == { ntg := [n2] }
#guard eqOf (eqRegister {} .nonThreeGpp n1 (some [n2])) .nonThreeGpp == [n1, n2]
#guard eqOf (eqRegister {} .nonThreeGpp n1 (some [n2])) .threeGpp == []
-- 5.3.14A
def sn : EqSnpns := eqSnpnStore { supported := true } .threeGpp false [9] [[1], [2]]
#guard eqSnpnOf sn .threeGpp [9] == [[1], [2]]
#guard eqSnpnOf sn .nonThreeGpp [9] == [[1], [2]]
#guard eqSnpnOf (eqSnpnStore sn .nonThreeGpp true [9] [[3]]) .nonThreeGpp [9] == [[3]]
#guard eqSnpnOf (eqSnpnStore sn .nonThreeGpp true [9] [[3]]) .threeGpp [9] == [[1], [2]]
#guard eqSnpnOf (eqSnpnStore sn .nonThreeGpp false [9] [[3]]) .threeGpp [9] == [[3]]
#guard eqSnpnOf (eqSnpnStore sn .threeGpp true [9] [[4]]) .nonThreeGpp [9] == [[1], [2]]
#guard equivalentSnpn sn .threeGpp [9] [1] [2] && !equivalentSnpn sn .threeGpp [8] [1] [2]
#guard eqSnpnStore {} .threeGpp false [9] [[1]] == {}
#guard eqSnpnOf (eqSnpnDelete sn (.entryUpdated [9])) .threeGpp [9] == []
#guard eqSnpnOf (eqSnpnDelete sn (.entryUpdated [8])) .threeGpp [9] == [[1], [2]]
#guard eqSnpnOnSwitchOff sn == sn

-- 5.3.15A
def regd : AccessData := { state := .registered .normalService, updateStatus := .updated, guti := some [7], taiList := [[1]], lastVisitedTai := some [1], store := Store.empty }
#guard (onGutiDeleted true true regd).updateStatus == .notUpdated
#guard (onGutiDeleted true true regd).state == .deregistered .normalService
#guard (onGutiDeleted true true regd).guti == none
#guard (onGutiDeleted false true regd).state == regd.state && (onGutiDeleted false true regd).guti == none
#guard (onGutiDeleted true false regd).updateStatus == .updated
#guard (onGutiDeleted true true { regd with state := .null }) == { regd with state := .null }

-- 5.3.16
#guard requestEdrx true false && !requestEdrx true true && !requestEdrx false false
def ed : Edrx := { negotiated := true }
#guard drxOf ed == .edrx
#guard drxOf { ed with emergencyPdu := true } == .ueSpecific
#guard drxOf {} == .ueSpecific
#guard drxOf (onEmergencyPduReleased { ed with emergencyPdu := true } false) == .edrx
#guard drxOf (onEmergencyPduReleased { ed with emergencyPdu := true } true) == .ueSpecific
#guard drxOf (onSyncProcedure (onEmergencyPduReleased { ed with emergencyPdu := true } true) true true) == .edrx
-- a service request with synchronization and no eDRX IE lifts the block but keeps eDRX
#guard drxOf (onSyncProcedure (onEmergencyPduReleased { ed with emergencyPdu := true } true) false false) == .edrx
#guard drxOf (onSyncProcedure (onEmergencyPduReleased { ed with emergencyPdu := true } true) true false) == .ueSpecific
#guard networkDrxFor ed true false == .ueSpecific && networkDrxFor ed true true == .edrx && networkDrxFor ed false false == .edrx

-- 5.3.17
def su : SgcUe := { supports := true, value := some 600 }
#guard (onConnectionReleased su .other).timer == PTimer.start 600
#guard (onConnectionReleased su .paging).timer == {}
#guard (onConnectionReleased su .emergency).timer == {}
#guard (onConnectionReleased { su with value := some 0 } .other).timer == {}
#guard (onConnectionReleased { su with supports := false } .other).timer == {}
#guard (onConnectionReleased { su with value := none } .other).timer == {}
#guard sgcActive true (some 5) && !sgcActive false (some 5) && !sgcActive true none
#guard amfT3447 {} .other true true 600 600 == PTimer.start 360
#guard amfT3447 {} .other true false 600 0 == PTimer.start 600
#guard amfT3447 (PTimer.start 7) .other true false 600 0 == PTimer.start 7
#guard amfT3447 {} .paging true true 600 600 == {}
#guard amfT3447 {} .other false true 600 600 == {}
#guard (onS1ToN1Accept { su with timer := PTimer.start 10 } (some 900)).value == some 900
#guard (onS1ToN1Accept { su with timer := PTimer.start 10 } (some 900)).timer == PTimer.start 10
#guard (onS1ToN1Accept su (some 900)).value == some 600
#guard (sgcSwitchOn { su with timer := PTimer.start 100 } true (some 30)).timer == PTimer.start 70
#guard (sgcSwitchOn { su with timer := PTimer.start 100 } true none).timer == PTimer.start 100
#guard (sgcSwitchOn { su with timer := PTimer.start 100 } true (some 100)).timer == {}
#guard (sgcSwitchOn { su with timer := PTimer.start 100 } false (some 1)).timer == {}

-- 5.3.18
#guard indicatesEcRestrictionSupport .nb && indicatesEcRestrictionSupport (.wb true false)
#guard !indicatesEcRestrictionSupport (.wb false false)
#guard !ecAllowedIn .ecRestricted n1 [n2] n1 && !ecAllowedIn .bothRestricted n1 [n2] n2
#guard ecAllowedIn .ecRestricted n1 [n2] [3] && ecAllowedIn .notRestricted n1 [n2] n1
#guard amfExtendedTimers true .notRestricted && amfExtendedTimers true .ceModeBRestricted
  && !amfExtendedTimers true .bothRestricted && !amfExtendedTimers false .notRestricted
#guard amfInitiatesGucu true false true true false == some { registrationRequested := true, releaseRequested := false }
#guard amfInitiatesGucu true false true true true == none
  && amfInitiatesGucu true false true false false == none
#guard amfInitiatesGucu false false true true false == none
#guard (amfInitiatesGucu false true true true false).isSome

-- 5.3.19
#guard t3448Value true true true 100 10 3 == some 103
#guard t3448Value true true true 100 10 11 == some 100
#guard t3448Value true true true 100 0 1 == some 101
#guard informCpBackoff true true true 100 10 3 (some 5) == (some 103, some 103)
#guard informCpBackoff true true false 100 10 3 (some 5) == (none, some 103)
#guard informCpBackoff false true true 100 10 3 (some 5) == (none, some 5)
#guard informCpBackoff true false true 100 10 3 (some 5) == (none, some 5)
#guard t3448Value false true true 100 10 3 == none
#guard t3448Value true false true 100 10 3 == none
#guard t3448Value true true false 100 10 3 == none
#guard storeCpBackoff none (some 103) == some 103 && storeCpBackoff (some 5) none == some 5
#guard mayRejectCpData (some 5) false true && !mayRejectCpData (some 5) true true
#guard mayRejectCpData (some 5) true false && !mayRejectCpData none false false

-- 5.3.19A.1
def pf : PlmnForbid := { forbiddenPlmn := [n1], forbiddenGprs := [n2], usimValid3gpp := false, usimValidNon3gpp := false }
#guard plmnT3245Start true {} 3600 == PTimer.start 3600
#guard plmnT3245Start true (PTimer.start 5) 3600 == PTimer.start 5
#guard plmnT3245Start false {} 3600 == {}
#guard plmnT3245Expiry false pf == {}
#guard plmnT3245Expiry true pf == pf
#guard plmnT3245SwitchOn false (PTimer.start 100) pf true (some 40) == (PTimer.start 60, pf)
#guard plmnT3245SwitchOn false (PTimer.start 100) pf true (some 400) == ({}, {})
#guard plmnT3245SwitchOn true (PTimer.start 100) pf true (some 400) == ({}, pf)
#guard plmnT3245SwitchOn false (PTimer.start 100) pf true none == (PTimer.start 100, pf)
#guard plmnT3245SwitchOn false (PTimer.start 100) pf false (some 400) == (PTimer.start 100, pf)

-- 5.3.19A.2
#guard snpnT3245Range false (some (5, 9)) == (h12, h24)
#guard snpnT3245Range true (some (5, 9)) == (5, 9)
#guard snpnT3245Range true none == (h12, h24)
#guard drawIn (5, 9) 12 == 7
#guard snpnT3245Start true true (some (5, 9)) 12 {} == PTimer.start 7
#guard snpnT3245Start true true (some (5, 9)) 12 (PTimer.start 3) == PTimer.start 3
#guard snpnT3245Start false false none 0 {} == {}
def sf : SnpnForbid := { permanent := [n1], temporary := [n2], permanentLocalized := [n1], temporaryLocalized := [n2], entryValid3gpp := false, entryValidNon3gpp := false }
#guard snpnT3245Expiry sf == {}
#guard snpnT3245SwitchOn (PTimer.start 100) sf true (some 99) == (PTimer.start 1, sf)
#guard snpnT3245SwitchOn (PTimer.start 100) sf true (some 100) == ({}, {})
#guard snpnT3245SwitchOn (PTimer.start 100) sf true none == (PTimer.start 100, sf)

end FiveGLean.TS24501.MM.Misc.Tests
