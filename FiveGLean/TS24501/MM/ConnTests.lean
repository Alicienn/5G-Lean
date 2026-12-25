/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.ConnProofs

/-!
# Executable runs of the N1 NAS signalling connection (clause 5.3.1)

Toy values: T3540 lasts 5 ticks.
-/

namespace FiveGLean.TS24501.MM.Conn.Tests

open FiveGLean.Core FiveGLean.TS24501.MM

def cfg : Cfg := { t3540 := 5, t3444 := 7, t3445 := 8, eCallOnly := true }

abbrev M (c : Cfg := cfg) (s : St := {}) := (ue c s).toMachine ExpiryOrder.canonical

def go (is : List (TInput In)) (c : Cfg := cfg) (s : St := {}) := (M c s).run (M c s).init is

def inp (i : In) : TInput In := .input i
def ticks (n : Nat) : List (TInput In) := List.replicate n .tick

def regMsg : PendMsg := { msg := .registration }
def srMsg : PendMsg := { msg := .serviceRequest }

/-! ## Identity for the lower layers -/

#guard idForLower { msg := .registration, taiInRegArea := true } == { sTmsi := true }
#guard idForLower { msg := .registration, taiInRegArea := false } == { guami := true }
#guard idForLower { msg := .registration, cfgUpdateTriggered := true } == {}
#guard idForLower { msg := .serviceRequest, acc := .untrustedNon3gpp } == { guami := true }
#guard idForLower { msg := .registration, acc := .trustedNon3gpp } == { guti := true }
#guard idForLower { msg := .registration, acc := .trustedNon3gpp, gutiAvailable := false }
  == { suci := true }
#guard idForLower { msg := .registration, acc := .wireline5gRg, gutiAvailable := false } == {}
#guard idForLower { msg := .registration, mappedFromEps := true }
  == { guami := true, mappedFromEps := true }
-- No 5G-GUTI: neither the 5G-S-TMSI nor the GUAMI, on 3GPP and untrusted access.
#guard idForLower { msg := .registration, gutiAvailable := false } == {}
#guard idForLower { msg := .serviceRequest, gutiAvailable := false, taiInRegArea := false } == {}
#guard idForLower { msg := .registration, acc := .untrustedNon3gpp, gutiAvailable := false } == {}
#guard idForLower { msg := .registration, gutiAvailable := false, mappedFromEps := true }
  == { guami := true, mappedFromEps := true }
#guard (estInds { iabNode := true } .threeGpp .registration).iab == true
#guard (estInds { iabNode := true } .threeGpp .cpServiceRequest).iab == true
#guard (estInds { iabNode := true } .threeGpp .deregistration).iab == false
#guard (estInds { iabNode := true } .untrustedNon3gpp .registration).iab == false

/-! ## Fallback -/

#guard fallbackAct {} == { enterIdle := true, proc := .mobilityRegistration, ulDataStatus := true, includeData := false, per535 := false }
#guard (fallbackAct { ulData := true }).proc == .serviceRequest
#guard (fallbackAct { prose := true }).proc == .serviceRequest
#guard (fallbackAct { pend := .deregistration }).proc == .pending
#guard (fallbackAct { pend := .deregistration }).ulDataStatus == false
#guard (fallbackAct { pend := .registration, reqTypeRelease := true }).ulDataStatus == false
#guard (fallbackAct { pend := .otherNas }).proc == .serviceRequest
#guard (fallbackAct { pend := .otherNas }).thenPending == true
#guard (fallbackAct { pend := .registration }).thenPending == false
#guard (fallbackInactive { prose := true }).proc == .mobilityRegistration
#guard (fallbackAct { prose := true }).proc == .serviceRequest
#guard (fallbackAct { notAllowedArea := true }).ulDataStatus == false
#guard (fallbackAct { notAllowedArea := true, emergencyPdu := true }).ulDataStatus == true
#guard (fallbackAct { notAllowedArea := true, signallingPending := true }).per535 == true
#guard (fallbackInactive { pend := .otherNas, nasTransportData := true }).includeData == true
#guard (fallbackInactive { pend := .registration, nasTransportData := true }).includeData == false

/-! ## RRC inactive -/

#guard requestRrcConnected .nasMessage { partiallyAllowed := true, taAllowed := false } == false
#guard requestRrcConnected .nasMessage { partiallyAllowed := true, taAllowed := true } == true
#guard requestRrcConnected .ulDataSuspended { locValidity := true, inNsAos := false } == false
#guard requestRrcConnected .prose { locValidity := true, inNsAos := false } == true
#guard inactiveResumeFailed .allExceptCat0 {} == .stay
#guard inactiveResumeFailed .other {} == .idleThen .mobilityRegistration
#guard inactiveResumeFailed .other { ulData := true } == .idleThen .serviceRequest
#guard inactiveResumeFailed .other { pend := .otherNas } == .idleThen .serviceRequest
#guard plmnSelected false .connectedInactive == .idle
#guard plmnSelected true .connectedInactive == .connectedInactive
#guard onSuspended .connected == .connectedInactive
#guard timingSyncReconnect true true .connectedInactive == true
#guard timingSyncReconnect true false .connectedInactive == false
#guard timingSyncReconnect false true .connectedInactive == false
#guard timingSyncReconnect true true .connected == false
#guard limitedServiceRecovery true (.registered .normalService) true == true
#guard limitedServiceRecovery false (.registered .normalService) true == false
#guard limitedServiceRecovery true (.registered .normalService) false == false

/-! ## T3540 cases -/

#guard startsT3540 cfg (.regReject 11 false false) == some .a
#guard startsT3540 cfg (.regReject 11 true false) == none
#guard startsT3540 cfg (.regReject 9 false false) == some .c
#guard startsT3540 cfg (.regReject 3 false false) == none
#guard startsT3540 { cfg with startOnIllegal := true } (.regReject 3 false false) == some .g
#guard startsT3540 cfg (.svcReject 28 false false false true false false) == some .d
#guard startsT3540 cfg (.svcReject 28 false true false true false false) == none
#guard startsT3540 cfg (.svcReject 22 false false false true true false) == some .j
#guard startsT3540 cfg (.svcReject 22 false false false false true false) == none
#guard startsT3540 cfg (.regAccept {} false false) == some .b
#guard startsT3540 cfg (.regAccept { followOnNone := false } false false) == none
#guard startsT3540 cfg (.regAccept { needV2x := true } false false) == none
#guard startsT3540 { cfg with startOnUnavail := true } (.regAccept { followOnNone := false } false true)
  == some .b1
#guard startsT3540 cfg (.svcAccept {} {} false false) == some .f
-- A message matching several cases gives all of them.
#guard startsT3540All cfg (.regAccept {} true false) == [.b, .m]
#guard startsT3540All cfg (.svcAccept {} { reqTypeRelease := true } true false) == [.f, .i, .m]
#guard startsT3540All cfg (.cuCommand { registrationRequested := true, noOtherIes := true }
  { cagCellNotAuthorized := true }) == [.e, .h]
-- Cases b, f, h and i only in 3GPP access.
#guard startsT3540On cfg .nonThreeGpp (.regAccept {} true false) == [.m]
#guard startsT3540On cfg .threeGpp (.regAccept {} true false) == [.b, .m]
#guard startsT3540On cfg .nonThreeGpp (.svcAccept {} {} false false) == []
#guard startsT3540 cfg (.svcAccept { signallingOrFallbackType := true } { reqTypeRelease := true } false false)
  == some .i
#guard startsT3540 cfg (.cuCommand { registrationRequested := true, noOtherIes := true } {}) == some .e
#guard runReactionAll [.b, .m] .userPlaneSetUp == some { stop := true, maySendUplink := true }
#guard runReactionAll [.b, .m] (.exceptionData true) == some { mayRelease := true }
#guard runReactionAll [.a] .userPlaneSetUp == none
#guard expiryActAll [.b, .c] == .releaseThenRegistration
#guard expiryActAll [.b, .m] == .release
#guard startsT3540 cfg (.deregAccept) == some .k
#guard startsT3540 cfg (.deregRequest true) == some .l
#guard startsT3540 cfg (.deregRequest false) == none
#guard Case.l.onExpiry == .releaseThenInitialRegistration

/-! ## Behaviour while T3540 runs -/

#guard runReaction .b .deregistrationRequest == some { stop := true, respond := true }
#guard runReaction .a .deregistrationRequest == none
#guard runReaction .f (.commonProcedure false) == some { stop := true, respond := true }
#guard runReaction .e .asReleased == some { stop := true, newRegistration := true }
#guard runReaction .m .ciotUserData == some { blockCiotUserData := true }
#guard runReaction .j (.exceptionData true) == some { mayRelease := true }
#guard runReaction .j (.exceptionData false) == none
#guard unavailRelease false true .registration == some (.registered .noCellAvailable)
#guard unavailRelease true true .registration == none
#guard unavailRelease false true .deregistration == some (.deregistered .noCellAvailable)
#guard plmnSearchRelease true false == true
#guard plmnSearchRelease true true == false
#guard followOnRelease true true true true false == true
#guard followOnRelease true false true true false == false
#guard followOnRelease true true false true false == false

/-! ## Runs of the machine -/

/-- Establishment: the initial NAS message triggers the request, the indication that
the RRC connection is established enters 5GMM-CONNECTED mode and sends the message. -/
def run1 := go [inp (.initialNas .threeGpp { msg := .registration } {} regMsg false),
    inp (.lower .threeGpp .rrcEstablished)]

#guard run1.1.st.m3 == .connected
#guard run1.2 == [.provideIdentity { sTmsi := true } { iab := false, choosePlmn := false, nssai := false, onboarding := false }, .requestEstablish, .sendInitial .registration]

/-- A REGISTRATION ACCEPT of case b starts T3540; it expires after 5 ticks: the
connection is released locally. -/
def run2 := go ([inp (.lower .threeGpp .rrcEstablished) ] ++
  [inp (.rx (.regAccept {} false false))] ++ ticks 4) cfg { m3 := .connected }

#guard run2.1.st.m3 == .connected
#guard run2.1.st.case3540 == some .b

def run3 := go ([inp (.rx (.regAccept {} false false))] ++ ticks 5) cfg { m3 := .connected }

#guard run3.1.st.m3 == .idle
#guard run3.1.st.case3540 == none
#guard run3.2 == [.released .threeGpp, .expiry .release]

/-- The reception of a DEREGISTRATION REQUEST while T3540 runs in case b stops it. -/
def run4 := go ([inp (.rx (.regAccept {} false false)), inp (.run .deregistrationRequest)]
  ++ ticks 10) cfg { m3 := .connected }

#guard run4.1.st.m3 == .connected
#guard run4.2 == [.react { stop := true, respond := true }]

/-- Case c: the expiry of T3540 releases the connection and registers. -/
def run5 := go ([inp (.rx (.regReject 9 false false))] ++ ticks 5) cfg { m3 := .connected }

#guard run5.2 == [.released .threeGpp, .expiry .releaseThenRegistration]

/-- The AS release with T3540 running in case c performs a new registration. -/
def run6 := go [inp (.rx (.regReject 9 false false)), inp (.lower .threeGpp .asReleased)] cfg
  { m3 := .connected }

#guard run6.1.st.m3 == .idle
#guard run6.2 == [.released .threeGpp, .newRegistration]

/-- eCall: the release of a connection established for eCall over IMS restarts T3444;
T3447 is started if not running. -/
def run7 := go [inp (.lower .threeGpp .asReleased)] cfg
  { m3 := .connected, eCall := some .ecallOverIms, t3447Value := some 20 }

#guard (run7.1.timers.remaining .t3444) == some 7
#guard (run7.1.timers.remaining .t3447) == some 20
#guard (run7.1.timers.remaining .t3540) == none

/-- Fallback with RRC inactive indication. -/
def run8 := go [inp (.lower .threeGpp .rrcSuspended), inp (.lower .threeGpp (.fallback { ulData := true }))]
  cfg { m3 := .connected }

#guard run8.1.st.m3 == .idle
#guard run8.2 == [.fallbackDone { enterIdle := true, proc := .serviceRequest, ulDataStatus := true, includeData := false, per535 := false }]

/-- Suspend and resume: the SERVICE REQUEST without container is dropped. -/
def run9 := go [inp (.lower .threeGpp .idleSuspend),
    inp (.initialNas .threeGpp { msg := .serviceRequest } {} srMsg false),
    inp (.lower .threeGpp .rrcResumed)] cfg { m3 := .connected }

#guard run9.1.st.m3 == .connected
#guard run9.2 == [.requestResume, .dropPending]

def run10 := go [inp (.lower .threeGpp .idleSuspend),
    inp (.initialNas .threeGpp { msg := .serviceRequest } {} { srMsg with hasNasContainer := true } false),
    inp (.lower .threeGpp .rrcResumed)] cfg { m3 := .connected }

#guard run10.2 == [.requestResume, .cipherAndSend .serviceRequest]

/-- A registration with the NG-RAN-RCU bit leaves the suspend indication. -/
def run11 := go [inp (.lower .threeGpp .idleSuspend),
    inp (.initialNas .threeGpp { msg := .registration } {} regMsg true)] cfg { m3 := .connected }

#guard run11.1.st.m3 == .idle
-- The registration is sent only after the RRC connection establishment is requested.
#guard run11.2.contains .requestEstablish
#guard !run11.2.contains (.sendInitial .registration)
#guard run11.1.st.pend == some regMsg

/-- Fallback at the RRC connection resume: the pending message is sent and the
establishment is not requested again. -/
def run11b := go [inp (.lower .threeGpp .idleSuspend),
    inp (.initialNas .threeGpp { msg := .serviceRequest } {} srMsg false),
    inp (.lower .threeGpp .resumeFallback)] cfg { m3 := .connected }

#guard run11b.1.st.m3 == .idle
#guard run11b.2 == [.requestResume, .sendInitial .serviceRequest]

/-- RRC inactive: the PLMN selection and the paging. -/
def run12 := go [inp (.plmnSelected true), inp (.requestRrc .nasMessage {}),
    inp (.lower .threeGpp .amfPaging)] cfg { m3 := .connectedInactive }

#guard run12.1.st.m3 == .idle
#guard run12.2 == [.requestRrcConnected, .handleAmfPaging]

/-- Non-3GPP access: the indication that the AS connection is established. -/
def run13 := go [inp (.initialNas .nonThreeGpp { msg := .registration, acc := .untrustedNon3gpp } {} regMsg false),
    inp (.lower .nonThreeGpp .asEstablished), inp (.lower .nonThreeGpp .asReleased)] cfg

#guard run13.1.st.mN == .idle
#guard run13.2 == [.provideIdentity { guami := true } { iab := false, choosePlmn := false, nssai := false, onboarding := false }, .sendInitial .registration, .released .nonThreeGpp]

/-- The release by the expiry of T3540 restarts the eCall timer and starts T3447 (the
timers of the release are not limited to the AS release indication). -/
def run14 := go ([inp (.rx (.regAccept {} false false))] ++ ticks 5) cfg
  { m3 := .connected, eCall := some .ecallOverIms, t3447Value := some 20 }

#guard run14.1.st.m3 == .idle
#guard run14.1.timers.remaining .t3444 == some 7
#guard run14.1.timers.remaining .t3447 == some 20

/-- Local release by entering PLMN-SEARCH: the same timers. -/
def run15 := go [inp .plmnSearch] { cfg with releaseOnPlmnSearch := true }
  { m3 := .connected, eCall := some .testCall, t3447Value := some 9 }

#guard run15.1.st.m3 == .idle
#guard run15.1.timers.remaining .t3445 == some 8
#guard run15.1.timers.remaining .t3447 == some 9

/-- A reaction that releases the connection while T3540 runs: same timers. -/
def run16 := go [inp (.rx (.regReject 9 false false)), inp (.run (.emergencyRequest false))]
  cfg { m3 := .connected, eCall := some .ecallOverIms }

#guard run16.1.st.m3 == .idle
#guard run16.1.timers.remaining .t3444 == some 7

/-- A REGISTRATION ACCEPT matching b) and m): both reactions apply. -/
def run17 := go [inp (.rx (.regAccept {} true false)), inp (.run (.exceptionData true))] cfg
  { m3 := .connected }

#guard run17.1.st.case3540 == some .b
#guard run17.1.st.others3540 == [.m]
#guard run17.2 == [.react { mayRelease := true }]

/-- Over non-3GPP access the case b does not start T3540. -/
def run18 := go [inp (.rxOn .nonThreeGpp (.regAccept {} false false))] cfg
#guard run18.1.st.case3540 == none

/-- Completion of a registration with unavailability information: the connection is
released and the state entered. -/
def run19 := go [inp (.completed .registration { unavailNoStart := true })] cfg
  { m3 := .connected, eCall := some .ecallOverIms }

#guard run19.1.st.m3 == .idle
#guard run19.2 == [.released .threeGpp, .enterState (.registered .noCellAvailable)]
#guard run19.1.timers.remaining .t3444 == some 7

/-- Follow-on request that cannot be sent: release option at the completion. -/
def run20 := go [inp (.completed .registration
    { followOnPending := true, followOnCannotSend := true })] { cfg with releaseOnFollowOn := true }
  { m3 := .connected }

#guard run20.1.st.m3 == .idle
#guard run20.2 == [.released .threeGpp]

def run21 := go [inp (.completed .registration { followOnPending := true })]
  { cfg with releaseOnFollowOn := true } { m3 := .connected }

#guard run21.1.st.m3 == .connected

/-- The reconnection on a RAN timing synchronization change needs the request. -/
def run22 := go [inp (.lower .threeGpp .ranTimingSyncChange)]
  { cfg with reconnectOnTimingSync := true } { m3 := .connectedInactive }

#guard run22.2 == []

def run23 := go [inp (.lower .threeGpp .reconnectRequested), inp (.lower .threeGpp .ranTimingSyncChange)]
  { cfg with reconnectOnTimingSync := true } { m3 := .connectedInactive }

#guard run23.2 == [.requestRrcConnected]

/-- The registration for the recovery after RRC_INACTIVE to RRC_IDLE with LIMITED-SERVICE
is due only upon entering NORMAL-SERVICE. -/
def run24 := go [inp (.enteredState (.registered .normalService) true),
    inp (.lower .threeGpp .inactiveToIdleLimited),
    inp (.enteredState (.registered .normalService) false),
    inp (.enteredState (.registered .normalService) true)] cfg { m3 := .connectedInactive }

#guard run24.2 == [.mobilityRegistration]

/-- RAN paging rejected by a MUSIM UE, with the paging restriction preferences. -/
def run25 := go [inp (.lower .threeGpp .ranPaging)]
  { cfg with musimRejectsRanPaging := true, includePagingRestriction := true }
  { m3 := .connectedInactive }

#guard run25.2 == [.rejectRanPaging true]

end FiveGLean.TS24501.MM.Conn.Tests
