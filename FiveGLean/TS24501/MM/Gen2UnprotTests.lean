/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.Gen2UnprotProofs

/-!
# Executable runs of the unprotected-reject handling

Toy values: identities are one-byte strings, the counter maximum is 3.
-/

namespace FiveGLean.TS24501.MM.Gen2.Unprot.Tests

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM
open FiveGLean.TS24501.MM.Gen2.Unprot

def acc0 : AccessData :=
  { state := .registeredInitiated, updateStatus := .updated, guti := some [7],
    taiList := [[1]], lastVisitedTai := some [1], store := Store.empty }

def ue0 : UeMm :=
  { tg := acc0, ntg := { acc0 with state := .deregistered .normalService }, net := .plmn,
    ePlmns := [[9]], eSnpns := [[8]], usimValid3gpp := true, usimValidNon3gpp := true,
    usimValidNonEps := true, entryValid3gpp := true, entryValidNon3gpp := true, counters := {},
    counterMax := 3, registrationAttempts := 4, serviceRequestAttempts := 2, suci := some [5],
    forbiddenOnboarding := [], servingNet := [0x21] }

def c0 : Ctx := { ue := ue0 }

def f0 : Facts := { cause := 3, net := [0x21], tai := [1] }

def cfg0 : Config := {}

-- #3 over 3GPP: 5U3, identities deleted, equivalent PLMNs deleted, counters, forbidden TAI
def o3 := handlePlmn cfg0 f0 c0
#guard o3.ctx.ue.tg.updateStatus == .roamingNotAllowed
#guard o3.ctx.ue.tg.guti == none
#guard o3.ctx.ue.tg.state == .deregistered .limitedService
#guard o3.ctx.ue.ePlmns == []
#guard o3.ctx.ue.counters.gprs == 1
#guard o3.ctx.ue.counters.nonGprs == 1
#guard o3.ctx.ue.registrationAttempts == 0
#guard o3.ctx.fbRoaming == [([0x21], [1])]
#guard o3.ctx.fbRoamingMem == [([0x21], [1])]
#guard o3.acts == [.stopT3510, .stopT3517, .startT3247 1800 3600, .searchSuitableCell]

-- #7 does not delete the equivalent PLMNs nor touch the non-GPRS counter
def o7 := handlePlmn cfg0 { f0 with cause := 7 } c0
#guard o7.ctx.ue.ePlmns == [[9]]
#guard o7.ctx.ue.counters.nonGprs == 0

-- a SERVICE REJECT resets the service request attempt counter
#guard (handlePlmn cfg0 { f0 with isRegReject := false } c0).ctx.ue.serviceRequestAttempts == 0

-- already registered over another access: only the forbidden TAI and the state
def oReg := handlePlmn cfg0 { f0 with registeredOther := true } c0
#guard oReg.ctx.ue.counters.gprs == 0
#guard oReg.ctx.ue.tg.updateStatus == .updated
#guard oReg.ctx.ue.tg.state == .deregistered .limitedService

-- counter at the maximum: proceed as in 5.5.1
def cMax : Ctx := { c0 with ue := { ue0 with counters := { gprs := 3 } } }
#guard (handlePlmn cfg0 f0 cMax).acts == [.stopT3510, .stopT3517, .startT3247 1800 3600, .proceed]

-- T3247 already running: not restarted
#guard (handlePlmn cfg0 f0 { c0 with t3247Running := true }).acts == [.stopT3510, .stopT3517, .searchSuitableCell]

-- protected message and causes not in the list are ignored
#guard handlePlmn cfg0 { f0 with integrity := true } c0 == ⟨c0, []⟩
#guard handlePlmn cfg0 { f0 with cause := 9 } c0 == ⟨c0, []⟩

-- optional attempt over non-3GPP access
#guard (handlePlmn { tryOther := true } { f0 with otherAccessAvail := true } c0).acts.contains (.attempt .nonThreeGpp)

-- either another access point or the other access, not both
def fN : Facts := { f0 with access := .nonThreeGpp, cause := 3, otherAccessAvail := true, otherApAvail := true }
#guard (handlePlmn { tryOther := true } fN c0).acts.contains .attemptOtherAp
#guard !(handlePlmn { tryOther := true } fN c0).acts.contains (.attempt .threeGpp)
#guard (handlePlmn { tryOther := true, preferAp := false } fN c0).acts.contains (.attempt .threeGpp)

-- #27 and #72 increment the N1 mode counters
#guard (handlePlmn cfg0 { f0 with cause := 27 } c0).ctx.n1Cnt == [([0x21], 1)]
#guard (handlePlmn cfg0 { f0 with cause := 72, access := .nonThreeGpp } c0).ctx.n1CntNon == [([0x21], 1)]

-- #11 outside the HPLMN increments the PLMN-specific counter; in the HPLMN it deletes identities
#guard (handlePlmn cfg0 { f0 with cause := 11 } c0).ctx.plmnCnt == [([0x21], 1)]
#guard (handlePlmn cfg0 { f0 with cause := 11, inHome := true } c0).ctx.ue.tg.updateStatus == .roamingNotAllowed
#guard (handlePlmn cfg0 { f0 with cause := 73, inHome := true, singleReg := true } c0).acts.contains .epsRoamingNotAllowed

-- #31 and #62
#guard (handlePlmn { discard62 := true } { f0 with cause := 62 } c0).acts == [.stopT3510, .stopT3517, .startT3247 1800 3600, .discard]
#guard (handlePlmn cfg0 { f0 with cause := 31, ciot := true } c0).ctx.ue.tg.updateStatus == .roamingNotAllowed

-- counters never exceed the maximum
#guard bump [([1], 3)] [1] 3 == [([1], 3)]
#guard bump [] [1] 3 == [([1], 1)]

-- T3247 expiry in a PLMN
def cExp : Ctx := { o3.ctx with plmnCnt := [([2], 1), ([3], 3)], fplmn := [[2], [3]], n1Cnt := [([2], 2)], n1Barred := [[2]], n1Enabled := false }
def oExp := plmnExpiry { cExp with ue := { cExp.ue with usimValid3gpp := false } }
#guard oExp.ctx.fbRoaming == []
#guard oExp.ctx.fplmn == [[3]]
#guard oExp.ctx.n1Barred == []
#guard oExp.ctx.n1Enabled
#guard oExp.ctx.ue.usimValid3gpp
#guard !oExp.ctx.t3247Running

-- switch off and USIM removal
#guard (onSwitchOff cExp).fplmn == [[3]]
#guard (onUsimRemoved cfg0 cExp).fplmn == [[3]]
#guard (onUsimRemoved { cleanOnUsimRemoval := false } cExp).fplmn == [[2], [3]]
#guard (onUsimRemoved cfg0 cExp).plmnCnt == []
#guard (onUsimRemoved { cleanOnUsimRemoval := false } cExp).snpnFb == (onSnpnSwitchOff cExp).snpnFb
#guard (onFplmnRemoval [2] cExp).plmnCnt == [([3], 3)]
#guard (onFplmnRemoval [2] cExp).fplmnNon == cExp.fplmnNon && (onFplmnRemoval [2] cExp).plmnCntNon == cExp.plmnCntNon

-- the maximum value is at most 10
#guard maxValid ue0
#guard !maxValid { ue0 with counterMax := 11 }

-- SNPN
def cS : Ctx := { c0 with ue := { ue0 with net := .snpn false false } }
def oS := handle cfg0 { f0 with cause := 36 } cS
#guard oS.acts == [.stopT3510, .stopT3517, .startT3247 900 1800, .proceed]
#guard oS.ctx.snpnCnt == [([0x21], 1)]
#guard (handle cfg0 { f0 with cause := 3 } cS).ctx.ue.counters.snpnThreeGpp == 1
#guard (handle cfg0 { f0 with cause := 3 } cS).ctx.ue.eSnpns == []
#guard (handle cfg0 { f0 with cause := 3, onboarding := true } cS).ctx.snpnCnt == [([0x21], 1)]
#guard (handle cfg0 { f0 with cause := 74, localized := some (100, 5000) } cS).acts.contains (.startT3247 100 1900)
#guard (handle cfg0 { f0 with cause := 75, localized := some (100, 5000) } cS).acts.contains (.startT3247 100 3700)
#guard (handle cfg0 { f0 with cause := 75, localized := some (100, 600) } cS).acts.contains (.startT3247 100 700)
#guard (handle cfg0 { f0 with cause := 11 } cS).acts == []

def cS2 : Ctx := { cS with snpnCnt := [([4], 1)], snpnFb := { perm3 := [[4], [5]], temp3 := [[4]] }, n1BarredSnpn := [[4]] }
#guard (onSnpnSwitchOff cS2).snpnFb.perm3 == [[5]]
#guard (snpnExpiry cS2).ctx.snpnFb.temp3 == []
#guard (snpnExpiry cS2).ctx.n1BarredSnpn == []
#guard (onEntryUpdated cfg0 [4] [] cS2).snpnFb.perm3 == [[5]]
#guard (onEntryUpdated { credHolder := true } [9] [[4]] cS2).snpnFb.perm3 == [[5]]
#guard (onEntryUpdated { credHolder := true } [9] [[5]] cS2).snpnFb.perm3 == [[4], [5]]

end FiveGLean.TS24501.MM.Gen2.Unprot.Tests
