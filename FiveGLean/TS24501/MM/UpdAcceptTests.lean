/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.UpdAcceptProofs

/-!
# Executable runs of the REGISTRATION ACCEPT of a mobility or periodic registration update

Toy values only: PLMN identities, TAIs, S-NSSAIs and IE payloads are one-byte
octet strings with no meaning; the decoder of `hook` is a toy decoder.
-/

namespace FiveGLean.TS24501.MM.Upd.Accept.Tests

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM
open FiveGLean.TS24501.MM.Upd.Accept
open FiveGLean.TS24501.MM.Reg (Kind AcceptView)
open FiveGLean.TS24501.MM.Reg.Accept (RegistrationAccept AmfConfig ReqFacts UeConfig Gt MicoIndication)

/-! ## AMF side -/

def rf : ReqFacts := { access := .threeGpp, kind := .initial }
def f0 : UpdFacts := { base := rf }
def c0 : UpdConfig := { base := { newGuti := some [0xA1], t3512Default := .ticks 54 } }

-- 5G-GUTI reallocation: part of the mobility update, optional for the periodic one
#guard gutiIe c0 f0 = some [0xA1]
#guard gutiIe c0 { f0 with periodic := true } = none
#guard gutiIe { c0 with reallocateGutiOnPeriodic := true } { f0 with periodic := true } = some [0xA1]
#guard gutiIe { c0 with base := { c0.base with gutiAllocatedByConfigUpdate := true } } f0 = none

-- the TAI list is optional
#guard (build c0 f0).base.taiList.isSome
#guard (build { c0 with includeTaiList := false } f0).base.taiList = none
#guard (build c0 f0).base.guti = some [0xA1]
#guard (build c0 { f0 with periodic := true }).base.guti = none
#guard (build c0 f0).base.t3512 = some (.ticks 54)
#guard (build c0 { f0 with base := { rf with access := .nonThreeGpp } }).base.t3512 = none

-- MICO mode is enabled only if requested and accepted
def fMico : UpdFacts := { f0 with base := { rf with micoRequested := some {} } }
def cMico : UpdConfig := { c0 with base := { c0.base with micoAccepted := true } }
#guard micoEnabledAfter cMico fMico
#guard !micoEnabledAfter cMico f0
#guard !micoEnabledAfter c0 fMico

-- T3513 and T3565
#guard timersOnRequest { c0 with t3565Running := true } f0 = [.stop .t3565]
#guard timersOnRequest { c0 with t3513Running := true, pagedNon3gpp := true } { f0 with allowedPduSessionStatus := some [] } = [.stop .t3513]
#guard timersOnRequest { c0 with t3513Running := true, pagedNon3gpp := true } f0 = []

-- MUSIM paging restriction
def fMusim : UpdFacts := { f0 with musim := true, pagingRestrictionIe := true }
#guard pagingRestrictionDecision { c0 with acceptPagingRestriction := true } fMusim = some true
#guard pagingRestrictionDecision c0 fMusim = some false
#guard pagingRestrictionDecision c0 f0 = none
#guard pagingRestrictionStored { c0 with acceptPagingRestriction := true } fMusim false = true
#guard pagingRestrictionStored c0 { fMusim with pagingRestrictionIe := false } true = false
#guard musimReleaseAfterCompletion { c0 with supportsN1Release := true } { fMusim with nasReleaseRequested := true }
#guard !musimReleaseAfterCompletion c0 { fMusim with nasReleaseRequested := true }

-- unavailability: not in the ACCEPT of a periodic update
def cUn : UpdConfig := { c0 with base := { c0.base with unPerAccepted := true, unavailabilityDuration := some 60 }, requireEndReport := true }
def fUn : UpdFacts := { f0 with base := { rf with caps := { unPer := true }, satellite := true }, ueUnavailability := some (false, none, none) }
#guard (unavailabilityOutcome cUn fUn).config = some { duration := some 60 }
#guard (unavailabilityOutcome cUn fUn).eupr = some true
-- the configuration IE is produced without a duration or a start time
#guard (unavailabilityOutcome { cUn with base := { cUn.base with unavailabilityDuration := none } } fUn).config = some {}
#guard (unavailabilityOutcome cUn { fUn with periodic := true }).config = none
#guard (unavailabilityOutcome cUn { fUn with periodic := true }).storedDuration = some 60
-- due to UE reasons: the AMF stores the UE's values
#guard (unavailabilityOutcome cUn { fUn with ueUnavailability := some (true, some 10, some 5) }).config = some { duration := some 10, start := some 5 }
-- no IE and no network value: nothing stored
#guard (unavailabilityOutcome c0 fUn).storedDuration = none
-- F5: no Unavailability information IE: the stored values are deleted, no configuration IE
#guard (unavailabilityOutcome cUn { fUn with ueUnavailability := none }).storedDuration = none
#guard (unavailabilityOutcome cUn { fUn with ueUnavailability := none }).config = none
#guard considerUnreachable (some 5) 6 && !considerUnreachable (some 7) 6 && !considerUnreachable none 6

-- NG-RAN-RCU, SMS
#guard radioCapabilityAfterRcu { f0 with ngRanRcu := true } (some [1]) = none
#guard radioCapabilityAfterRcu f0 (some [1]) = some [1]
#guard (smsContextAfter { f0 with base := { rf with smsRequested := some true } } { access := .threeGpp, smsAllowed := true } { state := .registered }).smsAvailable
#guard !(smsContextAfter f0 { access := .threeGpp, smsAllowed := true } { state := .registered, smsAvailable := true }).smsAvailable

-- security after S1 mode to N1 mode
def cSec : UpdConfig := c0
def fSec : UpdFacts := { f0 with s1ToN1 := true, idle := true, ngKsiCurrent := true, additionalGuti := true, validNonCurrentKsi := true }
#guard (securityDecision cSec fSec).mode = some .currentNative
#guard (securityDecision { cSec with contextRetrievable := false } fSec).integrityFails
#guard (securityDecision { cSec with contextRetrievable := false } fSec).mode = none
#guard (securityDecision { cSec with failWithoutAdditionalGuti := true } { fSec with additionalGuti := false }).integrityFails
#guard (securityDecision cSec { fSec with idle := false }).mode = some .mappedKamfPrime
#guard (securityDecision { cSec with takeNativeIntoUse := true } { fSec with idle := false }).mode = some .nativeViaSmc
#guard (securityDecision cSec { fSec with idle := false, validNonCurrentKsi := false }).removeNonCurrentNative
#guard !(securityDecision cSec { f0 with s1ToN1 := false }).integrityFails

/-! ### PDU sessions -/

def pduA : AmfPdu := { psi := 1 }                                   -- single access, 3GPP
def pduB : AmfPdu := { psi := 2, access := .nonThreeGpp }           -- single access, non-3GPP
def pduMa : AmfPdu := { psi := 3, ma := true, up3gpp := true }      -- MA, user plane on 3GPP only
def pduMa2 : AmfPdu := { psi := 4, ma := true, up3gpp := true, upNon3gpp := true, multicast := true }
def pduEm : AmfPdu := { psi := 5, emergency := true }
def cP : UpdConfig := { c0 with pdus := [pduA, pduB, pduMa, pduMa2, pduEm] }

-- PDU session status: the UE reports nothing active over 3GPP
def fS : UpdFacts := { f0 with pduSessionStatus := some [5] }
#guard (pduSync cP fS).released = [1, 3]
#guard (pduSync cP fS).upReleased = [4]
#guard (pduSync cP fS).multicastRemoved = [4]
#guard (pduSync cP fS).status = some [5]
#guard (pduStatusIe cP fS) = some [5]
-- the UE agrees: nothing is released
#guard (pduSync cP { f0 with pduSessionStatus := some [1, 3, 4, 5] }).released = []
#guard (pduSync cP { f0 with pduSessionStatus := some [1, 3, 4, 5] }).status = some [1, 3, 4, 5]
-- no PDU session status IE in the request: none, unless synchronization is initiated
#guard pduStatusIe cP f0 = none
#guard pduStatusIe { cP with statusSync := true } f0 = some [1, 3, 4, 5]
#guard pduStatusIe cP { f0 with identityDerivable := false } = some []

-- Uplink data status
def fU : UpdFacts := { f0 with uplinkDataStatus := some [1, 5] }
#guard (uplinkReactivation cP fU).toSmf = [1, 5]
#guard (uplinkReactivation cP fU).result = [(1, true), (5, true)]
#guard (reactivationIes cP fU).2 = none
-- non-allowed area: refused with cause #28, except an emergency PDU session of a UE with high priority access
#guard (reactivationIes { cP with nonAllowedArea := true } fU) = (some [(1, false), (5, false)], some [(1, 28), (5, 28)])
#guard (reactivationIes { cP with nonAllowedArea := true, base := { cP.base with highPriorityAccess := true } } fU).1 = some [(1, false), (5, true)]
-- SMF failures and their causes
#guard errorCauseOf cP .outOfLadnArea = some 43
#guard (reactivationIes { cP with smf := fun p => if p == 1 then .upfResourceUnavailable else .established } fU).2 = some [(1, 92)]
#guard (reactivationIes { cP with smf := fun _ => .nsacUnavailable } { f0 with uplinkDataStatus := some [1] }) = (some [(1, false)], some [(1, 69)])
#guard (reactivationIes { cP with smf := fun _ => .other none } { f0 with uplinkDataStatus := some [1] }) = (some [(1, false)], none)
#guard (reactivationIes { cP with smf := fun _ => .other (some 90) } { f0 with uplinkDataStatus := some [1] }).2 = some [(1, 90)]
-- outside the NS-AoS: cause #69 may be indicated
#guard (reactivationIes { cP with smf := fun _ => .other none, outsideNsAos := [1] } { f0 with uplinkDataStatus := some [1] }).2 = some [(1, 69)]
-- no Uplink data status IE: no reactivation result
#guard reactivationIes cP f0 = (none, none)
-- T3447 running: the Uplink data status IE is ignored unless an exception applies
def cT : UpdConfig := { cP with base := { cP.base with t3447Running := true } }
#guard uplinkStatusIgnored cT { fU with uplinkDataStatus := some [1] }
#guard !uplinkStatusIgnored cT fU
#guard !uplinkStatusIgnored cT { f0 with uplinkDataStatus := some [1], pagingResponse := true }
#guard effectiveUplinkStatus cT { f0 with uplinkDataStatus := some [1] } = none
-- Allowed PDU session status
def fA : UpdFacts := { f0 with allowedPduSessionStatus := some [2] }
#guard allowedNotifications cP fA = [(2, true)]
#guard allowedNotifications cP { f0 with allowedPduSessionStatus := some [] } = [(2, false)]
#guard (reactivationIes cP fA).1 = some [(2, true)]
-- non-3GPP access path switching
#guard pathSwitchRelease cP { f0 with pathSwitch := true, uplinkDataStatus := some [4] } = [2, 4]
#guard pathSwitchRelease cP { f0 with pathSwitch := true } = [2, 4]
#guard pathSwitchRelease { cP with supportsOldNon3gppResources := true } { f0 with pathSwitch := true, nsonr := true } = [2, 4]
#guard pathSwitchRelease { cP with supportsOldNon3gppResources := true }
  { f0 with pathSwitch := true, nsonr := true, uplinkDataStatus := some [4] } = [2]
#guard pathSwitchRelease cP f0 = []
-- EPS bearer context status
#guard epsBearerContextStatusIe { cP with epsBearerStatus := some [5] } = some [5]
#guard epsBearerContextStatusIe { cP with epsBearerStatus := some [5], base := { cP.base with supportsN26 := false } } = none
-- PDU sessions released because of the requested NSSAI
#guard releasedForSlice { cP with pdus := [{ psi := 1, snssai := some [1] }, { psi := 2, snssai := some [2] }] } { f0 with base := { rf with requestedNssai := some [[1]] } } = [2]
-- emergency PDU session with access restrictions
def fE : UpdFacts := { f0 with accessRestricted := true, emergencyPduEstablished := true }
#guard (emergencyRestrictedAccept cP fE).released = [1, 2, 3, 4]
#guard (emergencyRestrictedAccept cP fE).emergencyRegistered
#guard pduStatusIe cP fE = some [5]
#guard (emergencyRestrictedAccept cP { fE with cagRestricted := true }).released = [1, 3, 4]
#guard !(emergencyRestrictedAccept cP f0).accepted
#guard (build cP fE).base.registrationResult.emergencyRegistered

-- the message
#guard (build cP fS).pduSessionStatus = some [5]
#guard (build cP fU).reactivationResult = some [(1, true), (5, true)]
#guard (build cP { f0 with periodic := true }).base.registrationResult.access = .threeGpp
#guard startsT3550 f0 (build c0 f0)
#guard !startsT3550 f0 (build c0 { f0 with periodic := true })
#guard (amfAfterSend c0 f0 { state := .registered } (build c0 f0)).1.state = .commonProcedureInitiated
#guard (amfAfterSend c0 f0 { state := .registered } (build c0 { f0 with periodic := true })).1.state = .registered

/-! ## UE side -/

def acc0 : AccessData :=
  { state := .registeredInitiated, updateStatus := .notUpdated, guti := none,
    taiList := [[1]], lastVisitedTai := none, store := Store.empty }

def ue0 : UeMm :=
  { tg := acc0, ntg := { acc0 with state := .registered .normalService, updateStatus := .updated },
    net := .plmn, ePlmns := [[9]], eSnpns := [], usimValid3gpp := true, usimValidNon3gpp := true,
    usimValidNonEps := true, entryValid3gpp := true, entryValidNon3gpp := true,
    counters := { gprs := 2, nonGprs := 1, nonThreeGpp := 3 }, counterMax := 3,
    registrationAttempts := 4, serviceRequestAttempts := 2, suci := some [5],
    forbiddenOnboarding := [], servingNet := [0x21] }

def ucfg0 : UeUpdConfig := { base := { access := .threeGpp, kind := .initial, registeredNet := [0x21] } }

def base1 : RegistrationAccept :=
  { registrationResult := { access := .threeGpp }, guti := some [0xAA], taiList := some [[2], [3]],
    equivalentPlmns := some [[0x22], [9]], t3512 := some (.ticks 54), t3502 := some (.ticks 12) }
def m1 : UpdAccept := { base := base1 }

def r1 := ueHandle { ucfg0 with base := { ucfg0.base with forbiddenPlmns := [[9]] } } ue0 m1
#guard (r1.1.acc .threeGpp).state = .registered .normalService
#guard (r1.1.acc .threeGpp).updateStatus = .updated
#guard (r1.1.acc .threeGpp).guti = some [0xAA]
#guard (r1.1.acc .threeGpp).taiList = [[2], [3]]
#guard r1.1.registrationAttempts = 0 && r1.1.serviceRequestAttempts = 0
#guard r1.1.suci = none
#guard r1.1.ePlmns = [[0x22], [0x21]]
#guard r1.2.head? = some (.base (.sendRegistrationComplete none))
#guard r1.2.contains (.base (.useTimerValue .t3512 (.ticks 54)))
#guard (view ucfg0 m1) = { t3502 := some 12, needsComplete := true }
-- an emergency PDU session keeps the forbidden PLMN until it is released
def ucfgEm : UeUpdConfig := { ucfg0 with emergencyPdu := true, base := { ucfg0.base with forbiddenPlmns := [[9]] } }
#guard (ueHandle ucfgEm ue0 m1).1.ePlmns = [[0x22], [9], [0x21]]
#guard (onEmergencyPduReleased ucfgEm (ueHandle ucfgEm ue0 m1).1).ePlmns = [[0x22], [0x21]]
#guard (onEmergencyPduReleased { ucfgEm with registeredForEmergency := true } (ueHandle ucfgEm ue0 m1).1).ePlmns =
  [[0x22], [9], [0x21]]
-- no TAI list: the old one stays valid; no list of equivalent PLMNs: the stored one is deleted
def m2 : UpdAccept := { base := { registrationResult := { access := .threeGpp } } }
#guard ((ueHandle ucfg0 ue0 m2).1.acc .threeGpp).taiList = [[1]]
#guard (ueHandle ucfg0 ue0 m2).1.ePlmns = []
#guard !((ueHandle ucfg0 ue0 m2).2.any fun | .base (.sendRegistrationComplete _) => true | _ => false)
-- "all PLMN registration area allocated" deletes the TAI list
#guard (((ueHandle ucfg0 ue0 { m2 with base := { m2.base with micoIndication := some { allPlmnRegistrationArea := true } } }).1).acc .threeGpp).taiList = []
-- the error cause #28: 5GMM-REGISTERED.NON-ALLOWED-SERVICE
def m28 : UpdAccept := { m2 with reactivationErrorCause := some [(1, 28)] }
#guard ((ueHandle ucfg0 ue0 m28).1.acc .threeGpp).state = .registered .nonAllowedService
#guard ((ueHandle ucfg0 ue0 { m2 with reactivationErrorCause := some [(1, 43)] }).1.acc .threeGpp).state = .registered .normalService

-- PDU session status of the ACCEPT
def uA : UePdu := { psi := 1 }
def uB : UePdu := { psi := 2, state := .activePending }
def uC : UePdu := { psi := 3, ma := true, up3gpp := true, multicast := true }
def uD : UePdu := { psi := 4, ma := true, up3gpp := true, upNon3gpp := true, multicast := true }
def ucfgP : UeUpdConfig := { ucfg0 with pdus := [uA, uB, uC, uD] }
def mS : UpdAccept := { m2 with pduSessionStatus := some [] }
#guard (uePduSync ucfgP mS).released = [1, 3]
#guard (uePduSync ucfgP mS).upReleased = [4]
#guard (uePduSync ucfgP mS).leftMulticast = [3, 4]
#guard (uePduSync ucfgP { m2 with pduSessionStatus := some [1, 3, 4] }) = {}
#guard (uePduSync ucfgP m2) = {}
-- non-3GPP access: only the sessions of that access
#guard (uePduSync { ucfgP with base := { ucfgP.base with access := .nonThreeGpp } } mS).released = []
#guard (uePduSync { ucfgP with base := { ucfgP.base with access := .nonThreeGpp } } mS).upReleased = [4]
-- the UE ignores the status after S1 to N1 in single-registration mode with IWK N26
def mIgn : UpdAccept := { mS with base := { mS.base with networkFeatureSupport := some { iwkN26 := true } } }
def ucfgIgn : UeUpdConfig := { ucfgP with includedPduStatus := true, singleRegistration := true, s1ToN1Idle := true, registeredPlmnEquivalentInS1 := true }
#guard ueIgnoresPduStatus ucfgIgn mIgn
#guard uePduSync ucfgIgn mIgn = {}
#guard !ueIgnoresPduStatus { ucfgIgn with singleRegistration := false } mIgn
-- persistent and emergency PDU sessions
#guard !releaseOnFeatureLoss {} { psi := 1, persistent := true } false
#guard releaseOnFeatureLoss {} { psi := 1, persistent := true } true
#guard !releaseOnFeatureLoss {} { psi := 1, emergency := true } false
#guard releaseOnFeatureLoss { imsVoPs := true, emc := 1 } { psi := 1, persistent := true, emergency := true } false
-- emergency registered: the non-emergency PDU sessions are released
#guard releasedForEmergencyRegistration { ucfgP with pdus := [uA, { psi := 9, emergency := true }] } { m2.base with registrationResult := { access := .threeGpp, emergencyRegistered := true } } = [1]
-- ATSSS not supported
#guard atsssRelease ucfgP { m2.base with networkFeatureSupport := some {} } = ([3, 4], [3, 4])
#guard atsssRelease ucfgP { m2.base with networkFeatureSupport := some { atsss := true } } = ([], [])
-- EPS bearer contexts
#guard qosFlowsDeleted { ucfg0 with qosFlows := [(1, 5), (2, 6)] } { m2 with epsBearerContextStatus := some [5] } = [2]
#guard qosFlowsDeleted { ucfg0 with qosFlows := [(1, 5), (2, 6)] } m2 = []
-- slices
#guard sliceAction ucfg0 [([1], [0x11])] { psi := 1, hplmnSnssai := some [0x11] } = .updateSnssai [1]
#guard sliceAction ucfg0 [([1], [0x11])] { psi := 1, hplmnSnssai := some [0x12] } = .localRelease
#guard sliceAction ucfg0 [([1], [0x11])] { psi := 1, hplmnSnssai := some [0x12], emergency := true } = .keep
#guard sliceAction { ucfg0 with releaseOnSliceMismatch := false } [] { psi := 1, hplmnSnssai := some [0x12] } = .keep

-- timers
#guard t3512Restart { ucfg0 with t3512Running := true, storedT3512 := some (.ticks 10) } base1
#guard !t3512Restart { ucfg0 with t3512Running := true, storedT3512 := some (.ticks 54) } base1
#guard !t3512Restart { ucfg0 with storedT3512 := some (.ticks 10) } base1
#guard effectiveT3512 { ucfg0 with storedT3512 := some (.ticks 10) } m2.base = some (.ticks 10)
#guard effectiveT3512 ucfg0 base1 = some (.ticks 54)
#guard activeTimerValue m2.base = none
#guard effectiveNon3gppTimer { ucfg0 with storedNon3gppTimer := some (.ticks 5), defaultNon3gppTimer := .ticks 9 } m2.base = .ticks 5
#guard effectiveNon3gppTimer { ucfg0 with defaultNon3gppTimer := .ticks 9 } m2.base = .ticks 9
#guard stopT3448 { ucfg0 with idleInitiated := true, t3448Running := true } m2.base
#guard !stopT3448 { ucfg0 with t3448Running := true } m2.base
-- extra actions
#guard (ueHandle { ucfgP with t3512Running := true, storedT3512 := some (.ticks 1) } ue0 { mS with base := base1 }).2.contains (.restartT3512 (.ticks 54))
#guard (ueHandle ucfgP ue0 mS).2.contains (.localReleasePdu [1, 3])
#guard (ueHandle ucfgP ue0 mS).2.contains (.leaveMulticast [3, 4])
#guard (ueHandle { ucfg0 with pathSwitchTriggered := true, base := { ucfg0.base with access := .nonThreeGpp } } ue0 m2).2.contains .considerDeregisteredOverOldNon3gpp
#guard (ueHandle { ucfg0 with pendingEsFallback := true } ue0 m2).2.contains .restartServiceRequest

-- CAG: with an emergency PDU session the UE enters LIMITED-SERVICE and releases its other 3GPP PDU sessions
def cagBase : RegistrationAccept := { m2.base with cagInformation := some { extended := false, entries := [{ plmn := [0x21], onlyViaCag := true, allowedCagIds := [] }] } }
def ucfgCag : UeUpdConfig := { ucfg0 with base := { ucfg0.base with caps := { cag := true } } }
#guard cagOutcome ucfgCag cagBase = some .plmnSearch
#guard cagOutcome { ucfgCag with emergencyPdu := true } cagBase = some .limitedService
#guard cagLocalRelease { ucfgCag with emergencyPdu := true, pdus := [uA, { psi := 9, emergency := true }] } cagBase = [1]
#guard cagLocalRelease { ucfgCag with pdus := [uA] } cagBase = []
#guard ((ueHandle ucfgCag ue0 { m2 with base := cagBase }).1.acc .threeGpp).state = .registered .plmnSearch

-- case o of clause 5.5.1.3.7: only the access of the message
def mBoth : UpdAccept := { base := { registrationResult := { access := .both } } }
def ueNotReg : UeMm := { ue0 with ntg := { acc0 with state := .deregistered .normalService } }
#guard registeredAccesses ueNotReg .threeGpp mBoth = [.threeGpp]
#guard registeredAccesses ue0 .threeGpp mBoth = [.threeGpp, .nonThreeGpp]
#guard registeredAccesses ue0 .threeGpp m2 = [.threeGpp]

-- the hook
def decode (ies : Bytes) : Option UpdAccept := if ies == [1] then some m1 else none
#guard ((hook ucfg0 decode ue0 { t3502 := none, needsComplete := true } [1]).acc .threeGpp).guti = some [0xAA]
#guard hook ucfg0 decode ue0 { t3502 := none, needsComplete := true } [2] = ue0

/-! ### Findings of the V3 review -/

-- F1: untrusted non-3GPP access defaults to NSSAI inclusion mode C
#guard inclusionModeOf { ucfg0.base with accessClass := .untrustedNonThreeGpp } m2.base = .c
#guard inclusionModeOf { ucfg0.base with accessClass := .wireline5gRg } m2.base = .b
#guard inclusionModeOf ucfg0.base m2.base = .d

-- F2, F3: the non-current native context is removed in 5GMM-CONNECTED mode only; a native SMC needs a valid KSIAMF
#guard !(securityDecision cSec { fSec with validNonCurrentKsi := false }).removeNonCurrentNative
#guard (securityDecision { cSec with takeNativeIntoUse := true } { fSec with idle := false, validNonCurrentKsi := false }).mode = some .mappedKamfPrime
#guard (securityDecision { cSec with takeNativeIntoUse := true } { fSec with idle := false, validNonCurrentKsi := false }).removeNonCurrentNative

-- F4: release after "unavailability due to UE reasons"
def fUeRs : UpdFacts := { fUn with ueUnavailability := some (true, some 10, some 5), base := { rf with caps := { unPer := true }, followOnPending := true } }
def cUeRs : UpdConfig := { cUn with base := { cUn.base with dlSignallingPending := true } }
#guard releasesImmediately cUeRs fUeRs
#guard !releasesImmediately cUeRs { fUeRs with ueUnavailability := none }
#guard releasesImmediately c0 f0

-- F6: follow-on request ignored while T3447 runs, except paging response, emergency services
def cT3447 : UpdConfig := { c0 with base := { c0.base with t3447Running := true } }
def fFo : UpdFacts := { f0 with base := { rf with followOnPending := true } }
#guard !effectiveFollowOn cT3447 fFo
#guard effectiveFollowOn cT3447 { fFo with pagingResponse := true }
#guard effectiveFollowOn cT3447 { fFo with emergencyServicesOngoing := true }
#guard effectiveFollowOn { cT3447 with base := { cT3447.base with highPriorityAccess := true } } fFo
#guard !effectiveFollowOn cT3447 { fFo with base := { fFo.base with kind := .emergency } }

-- F7: S-NSSAIs of the active PDN connections in the allowed NSSAI
def cPdn : UpdConfig := { c0 with pdnSnssais := [[7]] }
#guard allowedWithPdn cPdn { f0 with emmRegistered := true } (some [[1]]) = some [[1], [7]]
#guard allowedWithPdn cPdn f0 (some [[1]]) = some [[1]]
#guard allowedWithPdn { cPdn with base := { cPdn.base with supportsN26 := false } } { f0 with emmRegistered := true } (some [[1]]) = some [[1]]
#guard (build cPdn { f0 with emmRegistered := true }).base.allowedNssai = some [[7]]

-- F8: the UUAA-MM pending indication over either access
def cAa : AmfConfig := { aerialSubscriptionValid := true, uuaaDuringRegistration := true }
#guard serviceLevelAaIe cAa { rf with access := .nonThreeGpp, hasCaaUavId := true } = some { pending := true }

-- F9: no single-TAI restriction over non-3GPP access
#guard (assignTaiList { candidateTais := [[1], [2]] } { rf with access := .nonThreeGpp } []).length = 2

-- F10: LADN information deleted when the IEs are absent
#guard ladnDeletions m2.base = [.deleteLadnInformation, .deleteExtendedLadn]
#guard ladnDeletions { m2.base with ladnInformation := some [] } = [.deleteExtendedLadn]
#guard (ueHandle ucfg0 ue0 m2).2.contains .deleteLadnInformation

-- F11: disaster roaming result "no additional information"
def ucfgDis : UeUpdConfig := { ucfg0 with base := { ucfg0.base with kind := .disasterRoaming } }
def mDis : RegistrationAccept := { m2.base with registrationResult := { access := .threeGpp, disaster := some .noAdditionalInformation } }
#guard (resultActions { ucfgDis with rplmnForbidden := true } mDis).contains .considerRegisteredForDisasterRoaming
#guard (resultActions { ucfgDis with disasterBroadcast := true } mDis).contains .considerRegisteredForDisasterRoaming
#guard (resultActions ucfgDis mDis).contains .considerRegisteredForNormalService
#guard !(resultActions ucfgDis mDis).contains .considerRegisteredForDisasterRoaming

-- F12: the MPS / MCS indicator bits reset to "not valid"
def mMps : RegistrationAccept := { m2.base with networkFeatureSupport := some { mpsi := false, mcsi := true } }
#guard accessIdResets { ucfg0 with sessionsRelyOnMps := true } mMps = [.stopActingAsAccessIdentity 1 false]
#guard accessIdResets { ucfg0 with sessionsRelyOnMps := true, validAccessIdConfigMps := true } mMps = []
#guard accessIdResets { ucfg0 with sessionsRelyOnMcs := true } mMps = []
#guard accessIdResets { ucfg0 with sessionsRelyOnMps := true } m2.base = []

-- F13: local release after the SOR container only if it fails the integrity check and the UE seeks another network
def mSor : RegistrationAccept := { m2.base with sorTransparentContainer := some { listType := .plmnIdAndAct } }
#guard releasesAfterSor { ucfg0.base with sorIntegrityOk := false, seeksOtherNet := true } mSor
#guard !releasesAfterSor { ucfg0.base with sorIntegrityOk := false } mSor
#guard !releasesAfterSor { ucfg0.base with sorExpected := true, seeksOtherNet := true } m2.base
#guard releasesAfterSor { ucfg0.base with seeksOtherNet := true, releaseN1OnSor := true } mSor
#guard !releasesAfterSor { ucfg0.base with seeksOtherNet := true, releaseN1OnSor := true, sorCounterOk := false } mSor
-- forbidden TAIs of the message are not kept in the TAI list
#guard taiListWithoutForbidden { ucfg0.base with taiPlmn := fun _ => [0x21] } { m2.base with forbiddenTaisRoaming := some [[3]] } [[2], [3]] = [[2]]
-- registered for emergency services alone does not disable the forbidden PLMN filter
#guard newEquivalentPlmns { base := { ucfg0.base with kind := .emergency, forbiddenPlmns := [[9]] } }
  { m2.base with equivalentPlmns := some [[9], [0x22]] } = [[0x22], [0x21]]
#guard newEquivalentPlmns { emergencyPdu := true, base := { ucfg0.base with forbiddenPlmns := [[9]] } }
  { m2.base with equivalentPlmns := some [[9], [0x22]] } = [[9], [0x22], [0x21]]

-- F14: the WUS assistance IE is withheld for a UE with an active emergency PDU session
def cWus : UpdConfig := { c0 with base := { c0.base with wusAccepted := true, wusPaging := some [3] } }
def fWus : UpdFacts := { f0 with base := { rf with caps := { wusAssistance := true } } }
#guard (pagingAssistance cWus fWus).1 = some [3]
#guard (pagingAssistance cWus { fWus with emergencyPduEstablished := true }).1 = none

-- F15: the NID of the serving SNPN in the ACCEPT
def cNid : UpdConfig := { c0 with base := { c0.base with isSnpn := true }, servingSnpnChanged := true, nid := [0x0A] }
#guard (build cNid { f0 with base := { rf with caps := { esi := true } } }).nid = some [0x0A]
#guard (build cNid f0).nid = none

-- F22: the UE already registered for emergency services does not release again
#guard releasedForEmergencyRegistration { ucfgP with registeredForEmergency := true } { m2.base with registrationResult := { access := .threeGpp, emergencyRegistered := true } } = []

-- F25: the paging restriction decision needs an AMF supporting it
#guard pagingRestrictionDecision { c0 with supportsPagingRestriction := false } fMusim = none

-- F19: discontinuous coverage offset for a supporting UE, not only over satellite access
#guard discontinuousOffsetIe { discontinuousCoverageOffset := some 4 } { rf with caps := { discontinuousCoverage := true } } = some 4

end FiveGLean.TS24501.MM.Upd.Accept.Tests
