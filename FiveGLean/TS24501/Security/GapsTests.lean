/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.Security.GapsProofs

/-!
# Executable checks of the NAS security decisions of `Gaps`
-/

namespace FiveGLean.TS24501.Security.Gaps.Tests

open FiveGLean.Core FiveGLean.TS24501.Security

def kdf (b : Bytes) : Bytes := b.map (· + 1)
def nat : Ksi := ⟨.native, 1⟩
def full : SecCtx := ⟨nat, [1], some ⟨2, 2⟩, ⟨⟨5, 7⟩⟩, Rx.fresh, none⟩
def st : Store := ⟨some full, none⟩

#guard mayCreate true true .s1ToN1Mapped
#guard !mayCreate true false .s1ToN1Mapped
#guard selectAlg [3, 2, 1] (fun a => a == 2 || a == 1) == some 2
def full2 : SecCtx := { full with kamf := [9] }
#guard (Records.replaceFirst ⟨true, [full, full]⟩ true false full2).recs.length == 2
#guard (Records.replaceFirst ⟨false, [full]⟩ true false full2).recs == [full]
-- F1: different PLMN, previous context associated with the other access 5G-GUTI: kept in record 2
#guard (Records.replaceFirst ⟨true, [full]⟩ false true full2).recs == [full2, full]
#guard (Records.replaceFirst ⟨true, [full]⟩ false false full2).recs == [full2]
#guard (Records.replaceFirst ⟨true, [full]⟩ true true full2).recs == [full2]
#guard (markBothInvalid true true true true false ⟨some full, true⟩ ⟨some full, true⟩).1.valid == false
#guard (markBothInvalid true false true true false ⟨some full, true⟩ ⟨some full, true⟩).1.valid == true
-- F2: not deregistered over both accesses
#guard (markBothInvalid true true false true false ⟨some full, true⟩ ⟨some full, true⟩).1.valid == true
-- F3: abort of the initial registration is a trigger
#guard (storeBoth true true false true ⟨none, false⟩ ⟨none, false⟩ (some full) (some full) false false).1.valid
#guard !(storeBoth true true false false ⟨none, false⟩ ⟨none, false⟩ (some full) (some full) false false).1.valid
#guard ueMapped kdf [1] [7] false true ⟨[], ⟨1, 1⟩, 0, ⟨.mapped, 2⟩⟩ ==
  .context ⟨⟨.mapped, 2⟩, [2], some ⟨1, 1⟩, Tx.fresh, Rx.fresh, none⟩
#guard ueMapped kdf [1] [7] false false ⟨[], ⟨1, 1⟩, 0, ⟨.mapped, 2⟩⟩ == .invalid
#guard (match ueMapped kdf [1] [7] true false ⟨[], Algs.null, 0, ⟨.mapped, 3⟩⟩ with
  | .context c => c.kamf == [7] && c.ksi.value == 3 | .invalid => false)
#guard ueMappedEps (fun k _ => k) full none == none
#guard otherAccess .threeGpp full .idle == .activateAfterRegistrationAccept
-- F4: access and ngKSI of the command
#guard otherAccess .nonThreeGpp full .connected == .sendSmc .nonThreeGpp nat
#guard otherAccess .threeGpp full .connected == .sendSmc .threeGpp full.ksi
#guard ueIntraN1Checked false true full none == (full, true)
#guard ueIntraN1Checked true false full none == (full, true)
#guard (ueIntraN1Checked true true full none).2 == false
-- F5: failed change deletes the mapped context
#guard (s1ToN1Failed true true false (Store.takeMappedIntoUse st ⟨⟨.mapped, 2⟩, [3], none, Tx.fresh, Rx.fresh, none⟩ ⟨1, 1⟩)).current == some full
#guard (s1ToN1Failed false true false (Store.takeMappedIntoUse st ⟨⟨.mapped, 2⟩, [3], none, Tx.fresh, Rx.fresh, none⟩ ⟨1, 1⟩)).current.map (·.ksi.tsc) == some .mapped
-- F7, F8: counts of the mapped EPS context
def cnt : SecCtx := { full with tx := ⟨⟨5, 7⟩⟩, rx := ⟨some ⟨2, 3⟩, []⟩ }
#guard (amfMappedEps (fun k _ => k) cnt).2 == (⟨2, 3⟩, ⟨5, 7⟩)
#guard (ueMappedEps (fun k _ => k) cnt (some ⟨9, 9⟩)).map (fun r => (r.2.1, r.2.2.1)) ==
  some (⟨5, 7⟩, ⟨2, 3⟩)
#guard (otherAccessCounts true full).tx == Tx.fresh
#guard (otherAccessCounts false full).tx == full.tx
-- conditions of the items on the other access
def mapped : SecCtx := { full with ksi := ⟨.mapped, 3⟩ }
#guard otherAccessNativeInUse true true full .connected == some (.sendSmc .threeGpp nat)
#guard otherAccessNativeInUse true false full .connected == none
#guard otherAccessNativeInUse false true full .idle == none
#guard otherAccessNativeInUse true true mapped .idle == none
#guard otherAccessMappedInUse true true mapped mapped .connected ==
  some (.sendSmc .nonThreeGpp mapped.ksi)
#guard otherAccessMappedInUse true true full mapped .idle == none
#guard otherAccessMappedInUse true false mapped mapped .idle == none
#guard otherAccessAfterHandover true true full .idle == some .activateAfterRegistrationAccept
#guard otherAccessAfterHandover false true full .idle == none
#guard otherAccessAfterHandover true false full .connected == none
#guard (keepNativeAsNonCurrent true true true st mapped ⟨1, 1⟩).nonCurrent == some full
#guard keepNativeAsNonCurrent true false true st mapped ⟨1, 1⟩ == st
#guard (amfMappedWithKsi kdf [1] 4 ⟨1, 1⟩).ksi == ⟨.mapped, 4⟩
#guard (ueMappedEpsChecked (fun k _ => k) full none).2
#guard !(ueMappedEpsChecked (fun k _ => k) full (some ⟨0, 1⟩)).2
#guard initialMessage st == .integrity (some nat)
#guard initialMessage Store.empty == .plain
#guard amfCheckInitial st ⟨.native, 4⟩ true == .ksiUnknown
#guard amfCheckInitial st nat false == .macFailed
#guard amfCheckInitial st nat true == .ok
#guard amfAfterIsc true true true == .primaryAuthentication
#guard amfAfterIsc true false true == .freshMapped
#guard amfAfterIsc false false true == .primaryAuthentication
-- F11: value part = MAC (4 octets) then octet 7 (algorithms)
#guard containerIntegrityInput [1, 2, 3, 4, 5, 6, 7, 8] == [5, 6, 7, 8]
#guard reestablish .ok .smc true false == some ⟨.smc, true, true, false, true, false⟩
#guard (reestablish .ok .protectedReply false false).map (·.integrityProtected) == some true
#guard reestablish .macFailed .smc true true == none
#guard (splitInitial id true .registration [1] [1, 2] [2] none true).container == some [1, 2]
#guard (splitInitial id true .controlPlaneServiceRequest [1] [1] [] (some [5]) true).ciot == some [5]
-- F15: no valid context: cleartext only; CPSR container holds the non-cleartext IEs only
#guard (splitInitial id false .registration [1] [1, 2] [2] none true) == ⟨[1], none, none, false⟩
#guard (splitInitial id true .controlPlaneServiceRequest [1] [1, 2] [2] none true).container == some [2]
#guard closeToWrap 10 ⟨65535, 250⟩
#guard !closeToWrap 10 ⟨1, 0⟩
#guard amfWrapAction 10 false st ⟨65535, 250⟩ ⟨1, 0⟩ == .authenticate
-- F12: either count triggers
#guard amfWrapAction 10 false st ⟨1, 0⟩ ⟨65535, 250⟩ == .authenticate
#guard amfWrapAction 10 false ⟨some full, some { full with ksi := ⟨.native, 2⟩, tx := ⟨⟨1, 1⟩⟩ }⟩
  ⟨65535, 250⟩ ⟨1, 0⟩ == .useNonCurrent
#guard amfWrapAction 10 true st ⟨65535, 250⟩ ⟨1, 0⟩ == .continueCurrent
-- F13: the UE does not release with 5G-IA0
#guard !ueReleaseOnWrap true false true
#guard ueReleaseOnWrap false false true
#guard onIntegrityFailure false true false true (.initialRegistration false) == .authenticateThenSmc
#guard onIntegrityFailure true true false true (.mobilityRegistration true false) == .mappedThenSmc
#guard onIntegrityFailure false true false true (.deregistration true) == .ignore
-- F14: ignoring is an option of the AMF
#guard onIntegrityFailure false true false false (.deregistration true) == .proceed
#guard onIntegrityFailure false true false true (.deregistration false) == .authenticateThenSmc
#guard onIntegrityFailure false false true true (.serviceRequest false) == .smcOnly
#guard onIntegrityFailure false false true true (.serviceRequest true) == .serviceReject9
#guard rinmrForContainer false true && rinmrForContainer true false && !rinmrForContainer false false
#guard releaseAfterService true (fun n : Nat => n == 1) [1, 2, 3] == [1]
#guard releaseAfterFailedCheck true true (fun n : Nat => n == 1) [1, 2, 3] == [1]
#guard releaseAfterFailedCheck false true (fun n : Nat => n == 1) [1, 2, 3] == [1, 2, 3]
#guard releaseAfterFailedCheck true true (fun n : Nat => n == 9) [1, 2, 3] == [1, 2, 3]
#guard nullAllowed true false false false (.initialRegistration true)
-- F21: a normal initial registration never gets the null algorithms
#guard !nullAllowed true false false false (.initialRegistration false)
#guard !nullAllowed false true false false .serviceRequest
#guard nullAllowed false true false false .afterFailedAuth
#guard nullAllowed false false true false .afterFailedAuth
-- F22: UE side has no "no valid context" condition
#guard ueProcessesNull true false .serviceRequest
#guard ueProcessesNull false true .afterFailedAuth
#guard !ueProcessesNull true false (.initialRegistration false)
-- F23: Selected EPS algorithms IE only with N26, S1 mode and not after a failed authentication
def nullCmd : Smc.Command := ⟨⟨.native, 0⟩, Algs.null, [], false, false, none⟩
#guard (nullCommandEps true true true .serviceRequest nullCmd).epsAlgs == some Algs.null
#guard (nullCommandEps true true false .serviceRequest nullCmd).epsAlgs == none
#guard (nullCommandEps true true true .afterFailedAuth nullCmd).epsAlgs == none
#guard (nullCommandEps false true true .serviceRequest nullCmd).epsAlgs == none
-- F20: only the downlink count is reset
#guard (amfInitialSmc ⟨⟨.mapped, 1⟩, [1], none, ⟨⟨3, 3⟩⟩, ⟨some ⟨1, 1⟩, []⟩, none⟩ ⟨1, 1⟩ []).2.rx.largest == some ⟨1, 1⟩
#guard (amfInitialSmc ⟨⟨.mapped, 1⟩, [1], none, ⟨⟨3, 3⟩⟩, Rx.fresh, none⟩ ⟨1, 1⟩ []).2.tx == Tx.fresh
#guard needEpsAlgsSmc true true true false false
#guard !needEpsAlgsSmc false true true false false
#guard !needEpsAlgsSmc true true true true false
-- F24: the second procedure has no "provided" or disaster roaming condition
#guard secondSmcNeeded true true true
#guard !secondSmcNeeded true false true
-- F29: IMEISV when requested
#guard (peiOf true true [1] [2] [3] 0 false) == some (.imeisv [1])
-- F29: nothing disclosed if not requested
#guard (peiOf false true [1] [2] [3] 0 false) == none
#guard (peiOf true false [1] [2] [3] 4 true) == some (.mac [3] 4)
-- F28
#guard smcEapMessage true true [9] == some [9]
#guard smcEapMessage false true [9] == none
#guard aun3Key false true true [1] [2] == none
-- F30: stored algorithms are kept when nothing is received
#guard (setEpsAlgs true false { full with epsAlgs := some ⟨1, 1⟩ } none none).epsAlgs == some ⟨1, 1⟩
#guard (setEpsAlgs true true full none (some ⟨2, 2⟩)).epsAlgs == some ⟨2, 2⟩
#guard (setEpsAlgs true false full none (some ⟨2, 2⟩)).epsAlgs == full.epsAlgs
-- F41
#guard progressBoth == ⟨true, true⟩
#guard abortSmc (.serviceRequest false) == .registrationProcedure
#guard (emergencyFallback true true true).disableN1
-- F18: keys change only for an accepted command after 5G AKA with the partial context
#guard (adoptNewKeys true true true ⟨none, none, 4, 5⟩ [1] [2]).sorCounter == 0
#guard (adoptNewKeys true true false ⟨none, none, 4, 5⟩ [1] [2]).sorCounter == 4
#guard (adoptNewKeys false true true ⟨none, none, 4, 5⟩ [1] [2]).kausf == none
#guard aun3Key true true true [1] [2] == some [2]
#guard aun3Key true true false [1] [2] == some [1]
-- F16, F17
#guard (onPlmnSelection true true false st).store.current == none
#guard (onPlmnSelection true true false st).cleartextOnlyOverNewAccess
#guard (onPlmnSelection true true true st).store.current == some full
#guard (onPlmnSelection false true false st).store.current == some full
#guard !(onPlmnSelection false true false st).cleartextOnlyOverNewAccess

-- F1: valid context, no non-cleartext IE: still integrity protected
#guard (splitInitial id true .registration [1] [1] [] none false).integrityProtected
#guard (splitInitial id true .controlPlaneServiceRequest [1] [1] [] none false).integrityProtected
#guard !(splitInitial id false .registration [1] [1] [] none false).integrityProtected
-- F2: replayed capabilities are carried
#guard (amfInitialSmc ⟨⟨.mapped, 1⟩, [1], none, ⟨⟨3, 3⟩⟩, Rx.fresh, none⟩ ⟨1, 1⟩ [7, 8]).1.replayedCaps == [7, 8]
-- F3, F4: AMF release on wrap, UE deletes the ngKSI
#guard amfReleaseOnWrap false false true
#guard !amfReleaseOnWrap true false true
#guard !amfReleaseOnWrap false true true
#guard (ueBeforeNextUplinkAfterWrap ⟨some ⟨⟨.native, 1⟩, [1], none, Tx.fresh, Rx.fresh, none⟩, none⟩).current.isNone
-- F7: algorithms of the target MME
#guard amfSelectEpsAlgs [2, 1] [2, 1] (· == 1) (· == 2) == some ⟨1, 2⟩
#guard amfSelectEpsAlgs [2] [1] (· == 1) (· == 1) == none

end FiveGLean.TS24501.Security.Gaps.Tests
