/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.RegRequestProofs

/-!
# Executable runs of the REGISTRATION REQUEST builder and of the AMF side

Toy values only. Identities are short octet strings: the first byte of a
5G-GUTI is the identity of the PLMN that assigned it (`0x21` is the serving
PLMN, `0x09` the equivalent PLMN, `0x33` another one).
-/

namespace FiveGLean.TS24501.MM.Reg.RequestTests

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM FiveGLean.TS24501.MM.Reg
open FiveGLean.TS24501.MM.Reg.Request

def nssai0 : NssaiInput :=
  { intended := [[1], [2]], allowed := [], partiallyAllowed := [], configured := [[1], [2], [3]],
    defaultConfigured := [[9]], pending := [], choice := .configured, mapped := fun _ => none,
    timeUnavailable := fun s => s == [2], toReplace := [], s1ModeAdded := [],
    retryRejected := [] }

def cfg0 : Request.Config :=
  { access := .threeGpp, t3519 := 60, registeredEmergencyOtherAccess := false,
    handoverEmergencyPdu := false, s1RegisteredNoN26 := false, epsSecurityContext := false,
    native4gGuti := none, mapGuti := fun g => 0xEE :: g,
    gutiNet := fun g => match g with | a :: _ => [a] | [] => [],
    gutiNid := fun _ => none, suci := some [0xAA], onboardingSuci := some [0xBB], pei := [0xCC],
    storedSuciPreempts := true, t3519ForOnboardingSuci := false, attachRequest := [0xA7],
    dualRegistration := false, emmRegistered := false, requestSmsOverNas := false,
    otherUpdateTypeReason := false, prolongConnection := false, micoSupported := true,
    requestMico := false, supportsSprt := false, activeTime := none, requestT3512 := some [3],
    drx := none, nbN1Mode := false, nbN1Drx := none, extendedDrx := none, ladn := none,
    nssai := nssai0, sup := {}, mh := {}, eutraDisabled := false, epsUpip := true, nbS1Capable := false,
    classmark2 := [2], supportedCodecs := [3], inHomeOrSubscribed := true, nonSubscribedSnpn := false,
    networkAssignedRadioCapId := none, manufacturerRadioCapId := some [0x44], hasPolicySections := false,
    needsPolicyContainer := false, policyContainer := [0x55], needsNonCleartextIes := false,
    supportsCipheredBroadcast := false, needsNewCipherKeys := false, wusPaging := none, peipsPaging := none,
    lpWuspsPaging := none, wAgfN5gc := false, rgAun3 := false, uasRegistration := false,
    caaLevelUavId := [1], ussAddress := none, aaPayload := none, disasterPlmn := none, hplmn := [0x21] }

def acc0 : AccessData :=
  { state := .deregistered .normalService, updateStatus := .notUpdated, guti := none,
    taiList := [], lastVisitedTai := some [0x77], store := Store.empty }

def ue0 : UeMm :=
  { tg := acc0, ntg := acc0, net := .plmn, ePlmns := [[0x09]], eSnpns := [], usimValid3gpp := true,
    usimValidNon3gpp := true, usimValidNonEps := true, entryValid3gpp := true, entryValidNon3gpp := true,
    counters := {}, counterMax := 3, registrationAttempts := 0, serviceRequestAttempts := 0,
    suci := none, forbiddenOnboarding := [], servingNet := [0x21] }

def withGutis (a b : Option Bytes) : UeMm :=
  { ue0 with tg := { acc0 with guti := a }, ntg := { acc0 with guti := b } }

/-! ## The 5G-GUTI order -/

#guard (build cfg0 (withGutis (some [0x33, 1]) (some [0x21, 2])) .initial).1.mobileIdentity = .guti [0x21, 2]
#guard (build cfg0 (withGutis (some [0x33, 1]) (some [0x09, 3])) .initial).1.mobileIdentity = .guti [0x09, 3]
#guard (build cfg0 (withGutis (some [0x33, 1]) none) .initial).1.mobileIdentity = .guti [0x33, 1]
/- A 5G-GUTI is not stored as a SUCI, and T3519 is not started. -/
#guard (build cfg0 (withGutis (some [0x33, 1]) none) .initial).2.suci = none
#guard !startsT3519 cfg0 (withGutis (some [0x33, 1]) none) .initial

/-! ## The mapped 5G-GUTI and the Additional GUTI -/

def cfgMapped : Request.Config :=
  { cfg0 with s1RegisteredNoN26 := true, epsSecurityContext := true, native4gGuti := some [0x04] }

def mappedReq := (build cfgMapped (withGutis (some [0x33, 1]) (some [0x09, 3])) .initial).1

#guard mappedReq.mobileIdentity = .mappedGuti [0xEE, 0x04]
#guard mappedReq.additionalGuti = some [0x09, 3]
#guard mappedReq.ueStatus = some false
#guard mappedReq.epsNasMessageContainer = some [0xA7]

/-! ## SUCI: stored and reused while T3519 runs -/

def first := build cfg0 ue0 .initial

#guard first.1.mobileIdentity = .suci [0xAA]
#guard first.2.suci = some [0xAA]
#guard requestTimers cfg0 ue0 .initial = [.stop .t3502, .stop .t3511, .start .t3519 60]

/-- A fresh SUCI is available, but T3519 runs: the stored SUCI is sent again. -/
def second := build { cfg0 with suci := some [0xDD] } first.2 .initial

#guard second.1.mobileIdentity = .suci [0xAA]
#guard second.2.suci = some [0xAA]
#guard requestTimers { cfg0 with suci := some [0xDD] } first.2 .initial = [.stop .t3502, .stop .t3511]
/- Without the preemption choice, a held 5G-GUTI is sent while T3519 runs. -/
#guard (build { cfg0 with storedSuciPreempts := false } { first.2 with tg := { acc0 with guti := some [0x21, 9] } } .initial).1.mobileIdentity = .guti [0x21, 9]

/-! ## PEI, onboarding SUCI, disaster roaming -/

#guard (build { cfg0 with suci := none } ue0 .emergency).1.mobileIdentity = .pei [0xCC]
#guard (build { cfg0 with suci := none } ue0 .emergency).1.followOnRequest
#guard (build { cfg0 with suci := none } ue0 .initial).1.mobileIdentity = .noIdentity
def ueSnpn : UeMm := { ue0 with net := .snpn true false, eSnpns := [] }
#guard (build cfg0 ueSnpn .snpnOnboarding).1.mobileIdentity = .onboardingSuci [0xBB]
#guard (build cfg0 ueSnpn .snpnOnboarding).2.suci = none
#guard (build cfg0 ueSnpn .snpnOnboarding).1.requestedNssai = none
/- An SNPN 5G-GUTI of another SNPN is sent only with its NID. -/
#guard (build { cfg0 with gutiNid := fun _ => some [0x99] } { ueSnpn with tg := { acc0 with guti := some [0x33, 1] } } .initial).1.nid = some [0x99]
#guard (build { cfg0 with gutiNid := fun _ => none } { ueSnpn with tg := { acc0 with guti := some [0x33, 1] } } .initial).1.mobileIdentity = .suci [0xAA]
#guard (build { cfg0 with disasterPlmn := some [0x55] } ue0 .disasterRoaming).1.uePlmnWithDisasterCondition = some [0x55]
#guard (build { cfg0 with disasterPlmn := some [0x55] } ue0 .initial).1.uePlmnWithDisasterCondition = none

/-! ## Other IEs -/

/- The unavailable S-NSSAI [2] is dropped from the requested NSSAI. -/
#guard (build cfg0 ue0 .initial).1.requestedNssai = some [([1], none)]
/- No NSSAI at all: the default configured NSSAI with the indication. -/
#guard (requestedNssai { cfg0 with nssai := { nssai0 with configured := [] } } .initial) = (some [([9], none)], some true)
#guard (build cfg0 ue0 .initial).1.lastVisitedTai = some [0x77]
#guard (build cfg0 ue0 .initial).1.updateType = none
#guard (build { cfg0 with requestSmsOverNas := true } ue0 .initial).1.updateType = some ⟨true⟩
#guard (build { cfg0 with otherUpdateTypeReason := true } ue0 .initial).1.updateType = some ⟨false⟩
#guard (build { cfg0 with requestMico := true, supportsSprt := true } ue0 .initial).1.micoIndication = some ⟨true⟩
#guard (build { cfg0 with activeTime := some [8] } ue0 .initial).1.requestedT3512 = some [3]
#guard (build cfg0 ue0 .initial).1.requestedT3512 = none
/-- RACS: the manufacturer-assigned radio capability ID is used without a network-assigned one. -/
def cfgRacs : Request.Config := { cfg0 with sup := { racs := true, s1mode := true, atuc := true } }
#guard (build cfgRacs ue0 .initial).1.ueRadioCapabilityId = some [0x44]
#guard (build { cfgRacs with nbN1Mode := true } ue0 .initial).1.ueRadioCapabilityId = none
#guard (build cfgRacs ue0 .initial).1.mmCapability.s1mode
#guard !(build cfgRacs ue0 .disasterRoaming).1.mmCapability.s1mode
#guard (build cfgRacs ue0 .initial).1.s1UeNetworkCapability = some ⟨true, false⟩
#guard (build cfgRacs ue0 .initial).1.mmCapability.erNssai
#guard (build cfgRacs ue0 .initial).1.mmCapability.atuc
#guard !(build { cfgRacs with access := .nonThreeGpp } ue0 .initial).1.mmCapability.atuc
#guard (capabilityOf { cfg0 with sup := { proseL3imRelay := true } } .initial).proseMci
#guard (capabilityOf { cfg0 with sup := { mlcsup := true } } .initial).lcsUpp
/- NAS message container: only with a valid security context and non-cleartext IEs. -/
#guard !(build { cfg0 with needsNonCleartextIes := true } ue0 .initial).1.nasMessageContainer
#guard entireRequestInSmComplete cfg0 ue0
#guard !mayInitiate cfg0 { ue0 with tg := { acc0 with state := .registeredInitiated } } .initial
#guard !mayInitiate { cfg0 with registeredEmergencyOtherAccess := true } ue0 .emergency
#guard mayInitiate { cfg0 with registeredEmergencyOtherAccess := true, handoverEmergencyPdu := true } ue0 .emergency
/- The hook encodes the message and returns the context. -/
#guard (hook cfg0 (fun r => if r.mobileIdentity = .suci [0xAA] then [1] else [0]) ue0 .initial).1 = [1]
#guard (hook cfg0 (fun _ => []) ue0 .initial).2.1.suci = some [0xAA]

/- F8, F9, F10: the requested NSSAI. -/
def nssaiOf (n : NssaiInput) : Option (List Snssai) := (requestedNssai { cfg0 with nssai := n } .initial).1
def nssai1 : NssaiInput := { nssai0 with intended := [[1], [3], [4]], timeUnavailable := fun _ => false, configured := [[1], [3], [4], [5]] }
#guard nssaiOf nssai1 = some [([1], none), ([3], none), ([4], none)]
-- F9: a rejected S-NSSAI is not requested again, a partially rejected one in the TAI neither.
#guard nssaiOf { nssai1 with rejected := [[3]], partiallyRejectedHere := [[4]] } = some [([1], none)]
#guard nssaiOf { nssai1 with rejected := [[3]], retryRejected := [[3], [5]] } = some [([1], none), ([4], none), ([3], none)]
-- F8: a common NSSRG value for all, also for the retried ones; the S1 mode ones are exempt.
def nssrgVals (s : Bytes) : List Nat := if s == [1] || s == [3] then [7] else [8]
def nssrg1 : NssaiInput := { nssai1 with nssrgAvailable := true, nssrgChoice := 7, nssrgOf := nssrgVals, rejected := [[4]], retryRejected := [[4]], s1ModeAdded := [[6]] }
#guard nssaiOf nssrg1 = some [([1], none), ([3], none), ([6], none)]
#guard nssaiOf { nssrg1 with nssrgConstraint := [[4]] } = some [([6], none)]
-- F10: at most eight S-NSSAIs.
#guard (nssaiOf { nssai1 with intended := (List.range 12).map fun i => [(i + 20).toUInt8], configured := (List.range 12).map fun i => [(i + 20).toUInt8] }).map List.length = some 8
-- F17: the CIoT EPS bit follows the NB-S1 capability only.
#guard (s1NetworkCapability { cfg0 with nbS1Capable := true } .initial) = some ⟨false, true⟩
-- F18: the Additional GUTI has no eligibility condition (here a SNPN-less PLMN case with other-PLMN GUTI).
#guard additionalGutiOf cfg0 (withGutis (some [0x33, 1]) none) = some [0x33, 1]
-- Identity hook and emergency PDU kind.
#guard identityHook (fun _ => some (requestOf cfg0 ue0 .initial)) (fun i => if i = .suci [0xAA] then [9] else []) [1, 2] = [9]
#guard (requestOf cfg0 ue0 (.emergencyPdu false)).registrationType = .emergencyPdu false
#guard !isEmergencyRegistrationType (.emergencyPdu true) && isEmergencyRegistrationType .emergency
#guard (requestOf cfg0 ue0 (.emergencyPdu true)).followOnRequest = false
#guard smCompleteContainer cfg0 ue0 [1, 2] = some [1, 2]

/-! ## Clauses 5.5.1.2.6 and 5.5.1.2.6A -/

def em : EmergencyCtx :=
  { cause := 5, rejectOverThreeGppOrProtected := true, supportsOtherAccess := true, sharedNetwork := false,
    choice := .informUpperLayers, alreadyAttempted := false, existingEmergencyPdu := false,
    selectedEquivalent := false, sameSelectedNet := true }

#guard onReject em = [.enterNoSupi, .handleOtherAccess]
#guard onReject { em with cause := 11 } = [.actionsOf5_5_1_2_5, .informUpperLayers false]
#guard onReject { em with cause := 11, sharedNetwork := true, choice := .tryAgain } =
  [.actionsOf5_5_1_2_5, .selectPlmnOrSnpn, .initiateEmergencyRegistration]
#guard onReject { em with cause := 11, sharedNetwork := true, choice := .tryAgain, existingEmergencyPdu := true } =
  [.actionsOf5_5_1_2_5, .selectPlmnOrSnpn, .selectPlmnOrSnpn, .initiateEmergencyRegistration]
#guard onReject { em with cause := 11, sharedNetwork := true, choice := .tryAgain, alreadyAttempted := true } =
  [.actionsOf5_5_1_2_5, .selectPlmnOrSnpn]
-- F11: cause #5 in a shared network also enters 5GMM-DEREGISTERED.NO-SUPI.
#guard onReject { em with sharedNetwork := true } = [.enterNoSupi, .handleOtherAccess, .actionsOf5_5_1_2_5, .informUpperLayers false]
#guard onAbnormal em = [.actionsOf5_5_1_2_7, .informUpperLayers true]

def pdu : PduCtx :=
  { handoverOfPdnConnection := false, sameOrEquivalentNet := true, sameSelectedNet := true, choice := .tryAgain }

#guard notAccepted pdu false = [.actionsOf5_5_1_2_5]
#guard notAccepted pdu true = [.actionsOfAuthenticationReject, .initiateEmergencyRegistration]
#guard notAccepted { pdu with handoverOfPdnConnection := true } false = [.actionsOf5_5_1_2_5, .initiateEmergencyRegistration]
#guard onAbnormalPdu pdu .b = [.actionsOf5_5_1_2_7, .informUpperLayers true]
#guard onAbnormalPdu pdu .d = [.actionsOf5_5_1_2_7, .initiateEmergencyRegistration]

end FiveGLean.TS24501.MM.Reg.RequestTests

/-! ## The AMF side -/

namespace FiveGLean.TS24501.MM.Reg.AmfTests

open FiveGLean.Core FiveGLean.TS24501.MM FiveGLean.TS24501.MM.Reg FiveGLean.TS24501.MM.Reg.Amf

def cfg : Amf.Config :=
  { timers := fun _ => 6, nonCagCause := 7, retainOtherAmfGuti := false, identifyOnOldGuti := true,
    emergencyWithoutAuth := true }

abbrev M := (amf cfg).toMachine ExpiryOrder.canonical

def req (ies : Bytes) : TInput In := .input (.ul (.request (.initial .initial) ies none (.ok false)))
def acceptIn : TInput In :=
  .input (.decideAccept ⟨none, true⟩ [0xAC] true false)
def ticks (n : Nat) : List (TInput In) := List.replicate n .tick

def isAccept : Out → Bool | .dl (.accept _ _) => true | _ => false
def accepts (r : List Out) : Nat := (r.filter isAccept).length

def run (is : List (TInput In)) := M.run M.init is

#guard (run [req [1], acceptIn]).1.st.phase = .awaitingComplete [1] ⟨none, true⟩ [0xAC] 0 true
#guard (run [req [1], acceptIn]).1.st.st = .commonProcedureInitiated

/-- T3550 (6 ticks) expires five times: the ACCEPT is sent once and
retransmitted four times, then the procedure is aborted (5GMM-REGISTERED). -/
def lost := run ([req [1], acceptIn] ++ ticks 30)

#guard accepts lost.2 = 5
#guard lost.1.st.st = .registered
#guard lost.1.st.phase = .idle
#guard lost.1.st.bothGutis
#guard (run ([req [1], acceptIn] ++ ticks 18)).1.st.phase = .awaitingComplete [1] ⟨none, true⟩ [0xAC] 3 true
#guard accepts (run ([req [1], acceptIn] ++ ticks 18)).2 = 4

/-- The COMPLETE stops T3550: no retransmission. -/
def completed := run ([req [1], acceptIn, .input (.ul .complete)] ++ ticks 30)

#guard accepts completed.2 = 1
#guard completed.1.st.st = .registered

/- Case d: a request with the same IEs resends the ACCEPT without incrementing the counter;
different IEs abort the procedure and progress the new one. -/
#guard (run [req [1], acceptIn, req [1]]).1.st.phase = .awaitingComplete [1] ⟨none, true⟩ [0xAC] 0 true
#guard accepts (run [req [1], acceptIn, req [1]]).2 = 2
#guard (run [req [1], acceptIn, req [2]]).1.st.phase = .processing .initial [2] false
#guard (run [req [1], acceptIn, req [2]]).2.contains .abortRegistration

/- Case e: a second request with the same IEs is ignored, other IEs abort the first. -/
#guard (run [req [1], req [1]]).2 = [.ignoredRequest]
#guard (run [req [1], req [2]]).2 = [.abortRegistration, .progressInitial .initial [2]]

/-- Case a: a lower layer failure ends the procedure without resending. -/
def llf := run ([req [1], acceptIn, .input .lowerLayerFailure] ++ ticks 30)

#guard accepts llf.2 = 1
#guard llf.1.st.st = .registered
#guard llf.1.st.bothGutis

/- Cases b, i, j: rejections. -/
#guard (run [.input (.ul (.request (.initial .initial) [1] none (.protocolError .conditionalIeError)))]).2 = [.dl (.reject 100 [])]
#guard (run [.input (.ul (.request (.initial .initial) [1] none (.invalidSecurityCapabilities 23)))]).2 = [.dl (.reject 23 [])]
#guard (run [req [1], .input (.decideReject 76 true)]).2 = [.dl (.reject 7 [])]
#guard (run [.input (.ul (.request (.initial .initial) [1] none (.ok true))), .input (.decideReject 76 true)]).2 = [.dl (.reject 76 [])]

-- F13: no #76 for a UE without CAG support, whatever the flag.
#guard (run [req [1], .input (.decideReject 76 false)]).2 = [.dl (.reject 7 [])]
-- F15: a mobility update while processing does not abort the initial registration.
#guard !(run [req [1], .input (.ul (.request .mobility [5] none (.ok false)))]).2.contains .abortRegistration

/- Case g: a mobility registration update before the COMPLETE; case h: a DEREGISTRATION REQUEST. -/
#guard (run [req [1], acceptIn, .input (.ul (.request .mobility [5] none (.ok false)))]).2.contains (.progressUpdate [5])
#guard (run [req [1], acceptIn, .input (.ul (.request .mobility [5] none (.ok false)))]).1.st.st = .registered
#guard (run [req [1], acceptIn, .input (.ul .deregistrationRequest)]).2.contains .progressDeregistration

/-- Case f: an initial registration in 5GMM-REGISTERED. -/
def registered := run [req [1], .input (.decideAccept ⟨none, false⟩ [0xAC] false false)]

#guard registered.1.st.st = .registered
#guard (run [req [1], .input (.decideAccept ⟨none, false⟩ [0xAC] false false), req [2], .input (.genuineResult true)]).2.contains .deleteMmContext
#guard (run [req [1], .input (.decideAccept ⟨none, false⟩ [0xAC] false false), req [2], .input (.genuineResult false)]).1.st.st = .registered

/- Common procedures and the NAS message container. -/
#guard (run [req [1], .input (.startCommon .authentication)]).2 = [.common .authentication]
#guard (run [.input (.ul (.request (.initial .initial) [9] (some [1]) (.ok false)))]).1.st.phase = .processing .initial [1] false
#guard maySkipAuthentication cfg .emergency false
#guard !maySkipAuthentication cfg .emergency true
#guard !maySkipAuthentication cfg .initial false

end FiveGLean.TS24501.MM.Reg.AmfTests
