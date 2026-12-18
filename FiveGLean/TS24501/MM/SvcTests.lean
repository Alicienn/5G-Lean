/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.SvcProofs

/-!
# Executable runs of the service request procedure

Toy values only: a UE in 5GMM-REGISTERED.NORMAL-SERVICE with 5U1 UPDATED, one tick
is one second.
-/

namespace FiveGLean.TS24501.MM.Svc.Tests

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM FiveGLean.TS24501.MM.Svc
open FiveGLean.TS24501.MM.Svc.Request
open FiveGLean.TS24501.IE.Mm2 (ServiceType)
open FiveGLean.TS24501.IE.Mm1 (ControlPlaneServiceType)

def acc0 : AccessData :=
  { state := .registered .normalService, updateStatus := .updated, guti := some [0x21, 1],
    taiList := [[0x77]], lastVisitedTai := some [0x77], store := Store.empty }

def ue0 : UeMm :=
  { tg := acc0, ntg := acc0, net := .plmn, ePlmns := [[0x09]], eSnpns := [], usimValid3gpp := true,
    usimValidNon3gpp := true, usimValidNonEps := true, entryValid3gpp := true, entryValidNon3gpp := true,
    counters := {}, counterMax := 3, registrationAttempts := 0, serviceRequestAttempts := 0,
    suci := none, forbiddenOnboarding := [], servingNet := [0x21] }

/-- Cause 9 is handled, 111 is the abnormal case i, 99 is discarded. -/
def hooks : Hooks :=
  { request := requestHook
    accept := fun u _ _ => { ue := u }
    reject := fun u _ n _ =>
      if n = 9 then { ue := u, kind := .handled, outs := [] }
      else if n = 99 then { ue := u, kind := .discarded }
      else { ue := u, kind := .abnormal }
    authReject := fun u => u }

def cfg0 : Config :=
  { hooks := hooks, timers := ueDefaults 1, access := .threeGpp }

def ps (id : Nat) : Pdu := { id := id }

def run (cfg : Config) (u : UeMm) (is : List (TInput (Dl ⊕ UeIn))) :=
  let m := (ue cfg u).toMachine ExpiryOrder.canonical
  m.run m.init is

def trig (q : Req) (c : StartCtx := {}) : TInput (Dl ⊕ UeIn) := .input (.inr (.trigger q c))
def ev (e : UeIn) : TInput (Dl ⊕ UeIn) := .input (.inr e)

def stateOf (cfg : Config) (r : TState (UeMm × SvcUe) UeTimer × List (Ul ⊕ UeOut)) : UeState :=
  state cfg r.1.st.1
def t3517Running (r : TState (UeMm × SvcUe) UeTimer × List (Ul ⊕ UeOut)) : Bool :=
  r.1.timers.isRunning .t3517
def attempts (r : TState (UeMm × SvcUe) UeTimer × List (Ul ⊕ UeOut)) : Nat :=
  r.1.st.1.serviceRequestAttempts

def idleData : Req := { kind := .d, sessions := [{ id := 5, pendingData := true }] }
def paging : Req := { kind := .a }

/-! ## Case list and start conditions -/

#guard (refusal .threeGpp ue0 false false {} paging).isNone
#guard refusal .threeGpp ue0 true false {} paging == some .alreadyInitiated
#guard refusal .threeGpp (setState cfg0 ue0 .serviceRequestInitiated) false false {} paging == some .alreadyInitiated
-- T3346 running: refused unless paging, high priority, emergency, ES fallback, ...
#guard refusal .threeGpp ue0 false false { t3346Running := true } idleData == some .t3346
#guard (refusal .threeGpp ue0 false false { t3346Running := true } paging).isNone
#guard (refusal .threeGpp ue0 false false { t3346Running := true } { idleData with highPriority := true }).isNone
#guard (refusal .threeGpp ue0 false false { t3346Running := true } { idleData with emergencyPdu := true }).isNone
#guard (refusal .threeGpp ue0 false false { t3346Running := true } { kind := .h }).isNone
#guard (refusal .threeGpp ue0 false false { t3346Running := true } { idleData with elevatedSignalling := true }).isNone
#guard (refusal .threeGpp ue0 false false { t3346Running := true } { idleData with exceptionData := true }).isNone
#guard refusal .threeGpp ue0 false false { t3346Running := true, t3346StartedForExceptionData := true }
  { idleData with exceptionData := true } == some .t3346
#guard (refusal .threeGpp ue0 false false { t3346Running := true } { kind := .o, idle := false }).isNone
#guard (refusal .threeGpp ue0 false false { t3346Running := true } { kind := .g }).isNone
-- T3447, T3448, T3525
#guard refusal .threeGpp ue0 false false { t3447Running := true } idleData == some .t3447
#guard (refusal .threeGpp ue0 false false { t3447Running := true } paging).isNone
#guard refusal .threeGpp ue0 false false { t3448Running := true } { idleData with cp := true, cpData := some { kind := .sms } } == some .t3448
#guard (refusal .threeGpp ue0 false false { t3448Running := true } { paging with cp := true, cpData := some { kind := .sms } }).isNone
#guard refusal .threeGpp ue0 false true {} idleData == some .t3525
#guard (refusal .threeGpp ue0 false true {} paging).isNone
#guard (refusal .threeGpp ue0 false true { newNet := true } idleData).isNone
#guard (refusal .threeGpp ue0 false true {} { kind := .h }).isNone
-- update status, TAI list, other procedures
#guard refusal .threeGpp (ue0.setAcc .threeGpp { acc0 with updateStatus := .notUpdated }) false false {} paging == some .notUpdated
#guard refusal .threeGpp ue0 false false { taiInList := false } paging == some .taiNotInList
#guard refusal .threeGpp ue0 false false { otherProcedureOngoing := true } paging == some .otherProcedureOngoing
#guard refusal .threeGpp (setState cfg0 ue0 (.registered .attemptingRegistrationUpdate)) false false {} paging == some .stateNotAllowed
-- LADN, NB-N1, MUSIM, NS-AoS, other access, non-allowed area
#guard refusal .threeGpp ue0 false false { outsideLadn := true } { idleData with cp := true, cpData := some { kind := .ciotUserData } } == some .ladn
#guard refusal .threeGpp ue0 false false { outsideLadn := true } { idleData with smSignalling := true } == some .ladn
#guard (refusal .threeGpp ue0 false false { outsideLadn := true } { idleData with smSignalling := true, smException := true }).isNone
#guard refusal .threeGpp ue0 false false { nbN1 := true, upEstablished := 1 } { idleData with requestedUp := 1 } == some .nbN1
#guard (refusal .threeGpp ue0 false false { nbN1 := true, upEstablished := 1, multipleUp := true } { idleData with requestedUp := 1 }).isNone
#guard maxUpResources false = 1 && maxUpResources true = 2
#guard refusal .threeGpp ue0 false false { registeredForEmergency := true } { kind := .o, idle := false } == some .musimEmergency
#guard refusal .threeGpp ue0 false false { emergencyCallbackWindow := true } { kind := .o, idle := false } == some .emergencyCallback
#guard refusal .threeGpp ue0 false false {} { idleData with sessions := [{ id := 5, pendingData := true, inNsAos := false }] } == some .nsAos
def emSess : Req := { idleData with sessions := [{ id := 5, pendingData := true, emergency := true }] }
#guard refusal .threeGpp ue0 false false {} { emSess with emergencyOnOtherAccess := true } == some .otherAccessEmergency
#guard refusal .threeGpp ue0 false false {} { kind := .c, emergencyUpper := true, emergencyOnOtherAccess := true } == some .otherAccessEmergency
#guard (refusal .threeGpp ue0 false false {} { emSess with emergencyOnOtherAccess := true, handoverEmergency := true }).isNone
-- F2: case h has service type "emergency services fallback": not refused; an emergency PDU session in the Uplink data status IE is
#guard (refusal .threeGpp ue0 false false {} { kind := .h, emergencyOnOtherAccess := true }).isNone
#guard (refusal .threeGpp ue0 false false {} { emSess with emergencyOnOtherAccess := true, kind := .e }) == some .otherAccessEmergency
-- F1: the MUSIM release ban covers cases o, p and m with the release request
#guard refusal .threeGpp ue0 false false { registeredForEmergency := true } { kind := .p } == some .musimEmergency
#guard refusal .threeGpp ue0 false false { registeredForEmergency := true } { kind := .m, releaseRequest := true } == some .musimEmergency
#guard (refusal .threeGpp ue0 false false { registeredForEmergency := true } { kind := .m }).isNone
#guard refusal .threeGpp ue0 false false { emergencyCallbackWindow := true } { kind := .p } == some .emergencyCallback
-- F11: a response to paging is not refused for the NS-AoS; a partially allowed NSSAI is not the NS-AoS condition
#guard (refusal .threeGpp ue0 false false {} { kind := .a, sessions := [{ id := 5, pendingData := true, inNsAos := false }] }).isNone
#guard (refusal .threeGpp ue0 false false {} { idleData with sessions := [{ id := 5, pendingData := true, nsAllowed := false }] }).isNone
-- F10: outside the LADN service area SMS and location services messages are not refused, CIoT user data is
#guard (refusal .threeGpp ue0 false false { outsideLadn := true } { idleData with cp := true, cpData := some { kind := .sms } }).isNone
#guard refusal .threeGpp ue0 false false { outsideLadn := true } { idleData with cp := true, cpData := some { kind := .ciotUserData } } == some .ladn
-- F15: the T3448 exemption of a paged CP CIoT UE needs that the UE only uses such services
#guard Req.exemptT3448 { kind := .a, cp := true }
#guard !Req.exemptT3448 { kind := .a, cp := true, onlyCiotServices := false }
#guard refusal .threeGpp ue0 false false {} { idleData with restrictedArea := true } == some .nonAllowedArea
#guard (refusal .threeGpp ue0 false false {} { idleData with restrictedArea := true, elevatedSignalling := true }).isNone
#guard refusal .threeGpp ue0 false false { validStmsi := false } paging == some .noStmsi

/-! ## The SERVICE REQUEST -/

def st (q : Req) : Option ServiceType := (serviceRequest q).serviceType

#guard st { kind := .a } = some .mobileTerminatedServices
#guard st { kind := .b } = some .mobileTerminatedServices
#guard st { kind := .g } = some .mobileTerminatedServices
#guard st { kind := .a, highPriority := true } = some .mobileTerminatedServices
#guard st { kind := .c } = some .signalling
#guard st { kind := .c, emergencyUpper := true } = some .emergencyServices
#guard st { kind := .c, highPriority := true } = some .highPriorityAccess
#guard st { kind := .c, restrictedArea := true, elevatedSignalling := true } = some .elevatedSignalling
#guard st idleData = some .data
#guard st { idleData with highPriority := true } = some .highPriorityAccess
#guard st { kind := .d, sessions := [{ id := 5, pendingData := true, emergency := true }] } = some .emergencyServices
#guard st { kind := .f } = some .signalling
#guard st { kind := .f, sessions := [{ id := 3, pendingData := true }] } = some .data
#guard st { kind := .h } = some .emergencyServicesFallback
#guard st { kind := .h, highPriority := true } = some .emergencyServicesFallback
#guard st { kind := .i } = some .signalling
#guard st { kind := .i, pendingEmergencyRequestType := true } = some .emergencyServices
#guard st { kind := .j, sessions := [{ id := 2, upEstablished := true, activeBeforeFallback := true }] } = some .data
#guard st { kind := .j, sessions := [{ id := 2, emergency := true, activeBeforeFallback := true }] } = some .emergencyServices
#guard st { kind := .l } = some .signalling
#guard st { kind := .n, sessions := [{ id := 4, emergency := true, pendingData := true }] } = some .emergencyServices
#guard st { kind := .m } = some .signalling
#guard st { kind := .o } = some .signalling
#guard st { kind := .p } = some .mobileTerminatedServices

-- the Uplink data status IE
#guard (serviceRequest { kind := .a, sessions := [{ id := 5, pendingData := true }, ps 6] }).uplinkDataStatus = some [5]
#guard (serviceRequest { kind := .a, sessions := [ps 6] }).uplinkDataStatus = none
#guard (serviceRequest idleData).uplinkDataStatus = some [5]
#guard (serviceRequest { kind := .c, sessions := [{ id := 5, pendingData := true }] }).uplinkDataStatus = none
#guard (serviceRequest { kind := .c, sessions := [{ id := 7, alwaysOn := true }] }).uplinkDataStatus = some [7]
#guard (serviceRequest { kind := .c, sessions := [{ id := 7, alwaysOn := true, nsAllowed := false }] }).uplinkDataStatus = none
#guard (serviceRequest { kind := .c, sessions := [{ id := 7, alwaysOn := true, upEstablished := true }] }).uplinkDataStatus = none
#guard (serviceRequest { kind := .c, restrictedArea := true, elevatedSignalling := true, sessions := [{ id := 7, alwaysOn := true }] }).uplinkDataStatus = none
#guard (serviceRequest { kind := .h, sessions := [{ id := 5, pendingData := true }] }).uplinkDataStatus = none
#guard (serviceRequest { kind := .o, sessions := [{ id := 7, alwaysOn := true }] }).uplinkDataStatus = none
#guard (serviceRequest { idleData with sessions := [{ id := 5, pendingData := true, ladn := true, outsideLadnArea := true }] }).uplinkDataStatus = none
#guard (serviceRequest { idleData with restrictedArea := true, sessions := [{ id := 5, pendingData := true, areaAllowed := false }, { id := 6, pendingData := true }] }).uplinkDataStatus = some [6]
#guard (serviceRequest { kind := .j, sessions := [{ id := 2, upEstablished := true, activeBeforeFallback := true }, { id := 3, pendingData := true }] }).uplinkDataStatus = some [2, 3]
#guard (serviceRequest { kind := .m, releaseRequest := true, sessions := [{ id := 7, alwaysOn := true }] }).uplinkDataStatus = none
-- the Allowed PDU session status IE
def alt : List AltPdu := [{ id := 1 }, { id := 2, allowedOn3gpp := false }, { id := 3, psDataOffBlocks := true }, { id := 4, areaAllowed := false }]
#guard (serviceRequest { kind := .a, pagingNonThreeGpp := true, altSessions := alt }).allowedPduSessionStatus = some [1, 4]
#guard (serviceRequest { kind := .a, altSessions := alt }).allowedPduSessionStatus = none
#guard (serviceRequest { kind := .b, altSessions := alt }).allowedPduSessionStatus = some [1, 4]
#guard (serviceRequest { kind := .b, restrictedArea := true, altSessions := alt }).allowedPduSessionStatus = some [1]
#guard (serviceRequest { kind := .b }).allowedPduSessionStatus = some []
#guard (serviceRequest { kind := .o, altSessions := alt }).allowedPduSessionStatus = none
-- UE request type, paging restriction, S-TMSI, NAS message container, PDU session status
#guard (serviceRequest { kind := .o }).ueRequestType = some .nasSignallingConnectionRelease
#guard (serviceRequest { kind := .p }).ueRequestType = some .rejectionOfPaging
#guard (serviceRequest { kind := .m }).ueRequestType = none
#guard (serviceRequest { kind := .m, releaseRequest := true }).ueRequestType = some .nasSignallingConnectionRelease
#guard (serviceRequest { kind := .m, releaseRequest := true, pagingPreference := some ⟨.allExceptPduSessions, 0, 0⟩ }).pagingRestriction = none
#guard (serviceRequest { kind := .p, pagingPreference := some ⟨.allExceptPduSessions, 0, 0⟩ }).pagingRestriction.isSome
#guard (serviceRequest { kind := .a }).stmsi
#guard (serviceRequest { kind := .a, nonCleartextIes := true }).nasMessageContainer
#guard !(serviceRequest { kind := .a, nonCleartextIes := true, idle := false }).nasMessageContainer
#guard (serviceRequest { kind := .a, includePduSessionStatus := true, sessions := [ps 1, { id := 2, active := false }, { id := 3, ma := true }, { id := 4, ma := true, maUpOnThisAccess := true }] }).pduSessionStatus = some [1, 4]

/-! ## The CONTROL PLANE SERVICE REQUEST -/

def cpt (q : Req) : Option ControlPlaneServiceType := (cpServiceRequest { q with cp := true }).cpServiceType

#guard cpt { kind := .a } = some .mobileTerminating
#guard cpt { kind := .b } = some .mobileTerminating
#guard cpt { kind := .c } = some .mobileOriginating
#guard cpt { kind := .c, emergencyUpper := true } = some .emergencyServices
#guard cpt { kind := .c, emergencyUpper := true, wbN1 := false } = some .mobileOriginating
#guard cpt { kind := .d, upData := true, sessions := [{ id := 5, pendingData := true, emergency := true }] } = some .emergencyServices
#guard cpt { kind := .d, upData := true, sessions := [{ id := 5, pendingData := true }] } = some .mobileOriginating
#guard cpt { kind := .h } = some .emergencyServicesFallback
#guard cpt { kind := .i } = some .mobileOriginating
#guard cpt { kind := .j } = some .mobileOriginating
#guard cpt { kind := .o } = some .mobileOriginating
#guard cpt { kind := .p } = some .mobileTerminating
#guard cpt { kind := .m } = some .mobileOriginating
#guard (cpServiceRequest { kind := .a, cp := true, upData := true, sessions := [{ id := 5, pendingData := true }] }).uplinkDataStatus = some [5]
#guard (cpServiceRequest { kind := .h, cp := true, sessions := [{ id := 5, pendingData := true }] }).uplinkDataStatus = none
#guard (cpServiceRequest { kind := .j, cp := true, sessions := [{ id := 5, activeBeforeFallback := true }] }).uplinkDataStatus = some [5]
#guard (cpServiceRequest { kind := .o, cp := true, sessions := [{ id := 5, pendingData := true }] }).uplinkDataStatus = none
#guard (cpServiceRequest { kind := .a, cp := true, pagingNonThreeGpp := true, sessions := [{ id := 5, controlPlaneOnly := true }], altSessions := [] }).allowedPduSessionStatus = none
#guard (cpServiceRequest { kind := .a, cp := true, pagingNonThreeGpp := true, altSessions := alt }).allowedPduSessionStatus = some [1, 4]
-- the containers
def small : CpData := { kind := .ciotUserData, size := 100, ddx := true, psi := 5 }
#guard (cpServiceRequest { kind := .c, cp := true, cpData := some small }).ciot = some (.small .ciotUserData (some 5) true none)
#guard (cpServiceRequest { kind := .c, cp := true, cpData := some { small with size := 300 } }).ciot = some (.payload .ciotUserData (some 5) false)
#guard (cpServiceRequest { kind := .a, cp := true, cpData := some { kind := .sms, size := 20 } }).ciot = some (.small .sms none false none)
#guard (cpServiceRequest { kind := .d, cp := true, cpData := some { kind := .locationServices, size := 20, routingLen := 4 } }).ciot = some (.small .locationServices none false (some 4))
#guard (cpServiceRequest { kind := .d, cp := true, cpData := some { kind := .locationServices, size := 20 } }).ciot = some (.small .locationServices none false none)
#guard (cpServiceRequest { kind := .d, cp := true, cpData := some { kind := .locationServices, size := 20, routingLen := 4 }, includePduSessionStatus := true }).ciot = some (.payload .locationServices none true)
#guard (cpServiceRequest { kind := .i, cp := true }).ciot = none
#guard !(cpServiceRequest { kind := .i, cp := true }).nasMessageContainer
#guard (cpServiceRequest { kind := .i, cp := true, includePduSessionStatus := true }).nasMessageContainer

/-! ## T3517 and the state -/

def sentOk : (TState (UeMm × SvcUe) UeTimer × List (Ul ⊕ UeOut)) := run cfg0 ue0 [trig paging]
#guard stateOf cfg0 sentOk == .serviceRequestInitiated
#guard t3517Running sentOk
#guard sentOk.1.timers.remaining .t3517 == some 15
#guard sentOk.2 == [.inl (.request (serviceRequest paging))]
#guard (run cfg0 ue0 [trig { kind := .h }]).1.timers.remaining .t3517 == some 5
#guard (run { cfg0 with tickSeconds := 2 } ue0 [trig { kind := .h }]).1.timers.remaining .t3517 == some 2
#guard (run cfg0 ue0 [trig paging, trig paging]).2.length == 1
-- refused triggers send nothing
#guard (run cfg0 ue0 [trig idleData { t3346Running := true }]).2 == [.inr .stayInCellReselect]
#guard !t3517Running (run cfg0 ue0 [trig idleData { t3346Running := true }])
#guard (run cfg0 ue0 [trig { idleData with accessCategory := 4 } { t3346Running := true }]).2
  == [.inr .notInitiatedCongestion, .inr .stayInCellReselect]
-- a blocked request starts when T3346 is stopped
#guard (run cfg0 ue0 [trig idleData { t3346Running := true }, ev (.startConditions {})]).1.st.2.ongoing == some idleData
#guard t3517Running (run cfg0 ue0 [trig idleData { t3346Running := true }, ev (.startConditions {})])
#guard !t3517Running (run cfg0 ue0 [trig idleData { t3346Running := true }, ev (.startConditions { t3346Running := true })])
-- F1: explicit timer events start a blocked request, with a fresh context
#guard t3517Running (run cfg0 ue0 [trig idleData { t3346Running := true }, ev (.timerEnded .t3346 { t3346Running := true })])
#guard t3517Running (run cfg0 ue0 [trig idleData { t3447Running := true }, ev (.timerEnded .t3447 {})])
#guard t3517Running (run cfg0 ue0 [trig { idleData with cp := true, cpData := some { kind := .ciotUserData } } { t3448Running := true }, ev (.timerEnded .t3448 {})])
-- a fresh context that still refuses (T3447 now running) keeps the request blocked
#guard !t3517Running (run cfg0 ue0 [trig idleData { t3346Running := true }, ev (.timerEnded .t3346 { t3447Running := true })])
#guard (run cfg0 ue0 [trig idleData { t3346Running := true }, ev (.timerEnded .t3346 { t3447Running := true })]).1.st.2.blocked == some idleData
-- no blocked request: nothing is started
#guard !t3517Running (run cfg0 ue0 [ev (.timerEnded .t3346 {})])
-- F2: no always-on session is indicated for case c with elevated signalling in a non-allowed area
#guard (ulSessions { kind := .c, restrictedArea := true, elevatedSignalling := true, sessions := [{ id := 7, alwaysOn := true }] }).isEmpty
#guard (ulSessions { kind := .c, sessions := [{ id := 7, alwaysOn := true }] }).length == 1
-- F3: case m with the release request indicates no session
#guard (ulSessions { kind := .m, releaseRequest := true, sessions := [{ id := 7, alwaysOn := true }] }).isEmpty
-- the change to S1 mode completes only case h
#guard (run cfg0 ue0 [trig idleData, ev .changedToS1Success]).1.st.2.ongoing == some idleData
-- the paging over non-3GPP access stops T3346
#guard (run cfg0 ue0 [trig { paging with pagedOnNonThreeGpp := true } { t3346Running := true }]).2.contains (.inr .stopT3346)

/-! ## Accept and reject -/

def accepted := run cfg0 ue0 [trig idleData, .input (.inl (.accept []))]
#guard stateOf cfg0 accepted == .registered .normalService
#guard !t3517Running accepted
#guard accepted.2.contains (.inr .accepted)
#guard attempts (run cfg0 { ue0 with serviceRequestAttempts := 3 } [trig idleData, .input (.inl (.accept []))]) == 0
def rejected9 := run cfg0 { ue0 with serviceRequestAttempts := 3 } [trig idleData, .input (.inl (.reject 9 []))]
#guard stateOf cfg0 rejected9 == .registered .normalService && !t3517Running rejected9 && attempts rejected9 == 0
#guard rejected9.2.contains (.inr (.rejected 9))
def rejectedI := run cfg0 { ue0 with serviceRequestAttempts := 3 } [trig idleData, .input (.inl (.reject 111 []))]
#guard stateOf cfg0 rejectedI == .registered .normalService && !t3517Running rejectedI && attempts rejectedI == 3
#guard rejectedI.2.contains (.inr .releaseLocally)
-- a discarded SERVICE REJECT leaves the procedure running
def discarded := run cfg0 ue0 [trig idleData, .input (.inl (.reject 99 []))]
#guard stateOf cfg0 discarded == .serviceRequestInitiated && t3517Running discarded

/-! ## The abnormal cases -/

-- a) T3517 expiry: counter incremented, T3525 at five
def expired (u : UeMm) (q : Req) := run cfg0 u ([trig q] ++ TimedMachine.ticks 15)
#guard stateOf cfg0 (expired ue0 idleData) == .registered .normalService
#guard !t3517Running (expired ue0 idleData)
#guard attempts (expired ue0 idleData) == 1
#guard attempts (expired { ue0 with serviceRequestAttempts := 4 } idleData) == 5
#guard (expired { ue0 with serviceRequestAttempts := 4 } idleData).1.timers.isRunning .t3525
#guard (expired { ue0 with serviceRequestAttempts := 4 } idleData).1.timers.remaining .t3525 == some 60
#guard !(expired { ue0 with serviceRequestAttempts := 3 } idleData).1.timers.isRunning .t3525
#guard attempts (expired { ue0 with serviceRequestAttempts := 5 } paging) == 5
-- not counted: paging, high priority, emergency PDU session, connected mode
#guard attempts (expired ue0 paging) == 0
#guard attempts (expired ue0 { idleData with highPriority := true }) == 0
#guard attempts (expired ue0 { idleData with emergencyPdu := true }) == 0
#guard attempts (expired ue0 { idleData with emergencyPduEstablished := true }) == 0
#guard attempts (expired ue0 { idleData with exceptionData := true }) == 0
#guard attempts (expired ue0 { idleData with idle := false }) == 0
#guard attempts (expired ue0 { kind := .h }) == 0
#guard (expired { ue0 with serviceRequestAttempts := 4 } { idleData with accessCategory := 4 }).2.contains (.inr .notInitiatedT3525)
#guard !(expired { ue0 with serviceRequestAttempts := 4 } idleData).2.contains (.inr .mayAttemptEutra)
#guard ((run { cfg0 with attemptEutraAtT3525 := true } { ue0 with serviceRequestAttempts := 4 } ([trig idleData] ++ TimedMachine.ticks 15)).2.contains (.inr .mayAttemptEutra))
-- T3525 blocks a new attempt, but not a paging; it starts again when T3525 expires
def blockedRun := run cfg0 { ue0 with serviceRequestAttempts := 4 } ([trig idleData] ++ TimedMachine.ticks 15 ++ [trig idleData])
#guard stateOf cfg0 blockedRun == .registered .normalService
#guard blockedRun.1.st.2.blocked == some idleData
#guard (run cfg0 { ue0 with serviceRequestAttempts := 4 } ([trig idleData] ++ TimedMachine.ticks 15 ++ [trig paging])).1.st.2.ongoing == some paging
#guard stateOf cfg0 (run cfg0 { ue0 with serviceRequestAttempts := 4 } ([trig idleData] ++ TimedMachine.ticks 15 ++ [trig idleData] ++ TimedMachine.ticks 60)) == .serviceRequestInitiated
-- emergency services fallback and emergency PDU session failures
#guard (expired ue0 { kind := .h }).2.contains (.inr .informUpperLayersFailure)
#guard (expired ue0 { idleData with emergencyPdu := true }).2.contains (.inr .informUpperLayersFailure)
#guard (run { cfg0 with emergencyFailure := .deregisterAndRegister } ue0 ([trig { idleData with emergencyPdu := true }] ++ TimedMachine.ticks 15)).2.contains (.inr .deregisterAndRegisterEmergency)
#guard !(run cfg0 ue0 ([trig { idleData with emergencyPdu := true } { samePlmn := false }] ++ TimedMachine.ticks 15)).2.contains (.inr .informUpperLayersFailure)
#guard (run cfg0 ue0 [trig { kind := .h }, ev .lowerLayerFailure]).2.contains (.inr .selectEutra)
#guard !(run { cfg0 with selectEutraForEsFallback := false } ue0 [trig { kind := .h }, ev .lowerLayerFailure]).2.contains (.inr .selectEutra)
#guard (run cfg0 ue0 [trig { idleData with emergencyPdu := true }, ev .lowerLayerFailure]).2.contains (.inr .informUpperLayersFailure)
-- b) barring
#guard stateOf cfg0 (run cfg0 ue0 [trig idleData, ev (.barred .category 4 false)]) == .registered .normalService
#guard !t3517Running (run cfg0 ue0 [trig idleData, ev (.barred .category 4 false)])
#guard (run cfg0 ue0 [trig idleData, ev (.barred .category 4 false)]).1.st.2.waitingBarring == some idleData
#guard attempts (run cfg0 ue0 [trig idleData, ev (.barred .category 4 false)]) == 0
#guard t3517Running (run cfg0 ue0 [trig idleData, ev (.barred .category 4 false), ev .barringAlleviated])
#guard (run cfg0 ue0 [trig { idleData with emergencyPdu := true }, ev (.barred .category 4 false)]).2.contains (.inr .informFailureToAccess)
-- ba) all categories except 0 and 2: category 2 attempts are not barred
#guard t3517Running (run cfg0 ue0 [trig { idleData with accessCategory := 2 }, ev (.barred .allExcept0And2 2 true)])
#guard !t3517Running (run cfg0 ue0 [trig idleData, ev (.barred .allExcept0And2 3 true)])
-- d) registration, e) switch off, f) de-registration collision
#guard (run cfg0 ue0 [trig idleData, ev .registrationTriggered]).2.contains (.inr .performRegistrationUpdate)
#guard !t3517Running (run cfg0 ue0 [trig idleData, ev .registrationTriggered])
#guard (run cfg0 ue0 [trig idleData, ev .switchOff]).2.contains (.inr .performDeregistration)
#guard !t3517Running (run cfg0 ue0 [trig idleData, ev .switchOff])
#guard (run cfg0 ue0 [trig idleData, ev (.deregistrationRequest true)]).2.contains (.inr .progressDeregistration)
#guard !t3517Running (run cfg0 ue0 [trig idleData, ev (.deregistrationRequest true)])
#guard t3517Running (run cfg0 ue0 [trig idleData, ev (.deregistrationRequest false)])
-- g, h) transmission failure: restart unless case o or p
#guard t3517Running (run cfg0 ue0 [trig idleData, ev (.transmissionFailure true true)])
#guard (run cfg0 ue0 [trig idleData, ev (.transmissionFailure true true)]).2.length == 2
#guard (run cfg0 ue0 [trig idleData, ev (.transmissionFailure false true)]).2.length == 2
#guard !t3517Running (run cfg0 ue0 [trig idleData, ev (.transmissionFailure true false)])
#guard (run cfg0 ue0 [trig idleData, ev (.transmissionFailure true false)]).2.contains (.inr .performRegistrationUpdate)
#guard !t3517Running (run cfg0 ue0 [trig { kind := .o, idle := false }, ev (.transmissionFailure false true)])
#guard (run cfg0 ue0 [trig { kind := .p }, ev (.transmissionFailure true true)]).2.contains (.inr .releaseNasConnection)
#guard stateOf cfg0 (run cfg0 ue0 [trig { kind := .p }, ev (.transmissionFailure true true)]) == .registered .normalService
-- j) notification while RRC inactive
#guard (run cfg0 ue0 [ev (.notificationRrcInactive { kind := .g })]).2.head? == some (.inr .toIdleMode)
#guard t3517Running (run cfg0 ue0 [ev (.notificationRrcInactive { kind := .g })])
-- l) lower layer failure, with the bounded retry of case m
#guard !t3517Running (run cfg0 ue0 [trig idleData, ev .lowerLayerFailure])
#guard stateOf cfg0 (run cfg0 ue0 [trig idleData, ev .lowerLayerFailure]) == .registered .normalService
#guard !t3517Running (run cfg0 ue0 [trig { kind := .m }, ev .lowerLayerFailure])
def mFails (n : Nat) := run { cfg0 with retryCaseM := true } ue0 ([trig { kind := .m }] ++ List.replicate n (ev .lowerLayerFailure))
#guard t3517Running (mFails 5)
#guard !t3517Running (mFails 6)
#guard (mFails 5).1.st.2.mRetries == 5
-- n) access for localized services lost
def localized := run cfg0 { ue0 with serviceRequestAttempts := 3 } [trig idleData, ev (.localizedAccessLost true false)]
#guard stateOf cfg0 localized == .registered .limitedService && !t3517Running localized && attempts localized == 0
#guard stateOf cfg0 (run cfg0 ue0 [trig idleData, ev (.localizedAccessLost true true)]) == .registered .plmnSearch
#guard t3517Running (run cfg0 ue0 [trig { idleData with emergencyPdu := true }, ev (.localizedAccessLost true false)])
-- authentication reject
#guard (run cfg0 ue0 [trig idleData, ev .authenticationReject]).2.contains (.inr .actionsOfAuthenticationReject)
#guard stateOf cfg0 (run cfg0 ue0 [trig idleData, ev .authenticationReject]) == .deregistered .noSupi
#guard (run cfg0 ue0 [trig { idleData with emergencyPdu := true }, ev .authenticationReject]).2.contains (.inr .informUpperLayersFailure)
#guard (run cfg0 ue0 [trig { kind := .h }, ev .authenticationReject]).2.contains (.inr .informUpperLayersFailure)
#guard (run { cfg0 with singleRegistration := true } ue0 [ev .changedToS1Mode]).2 == [.inr .disableN1]
-- pre-emption by an emergency request (implementation option)
#guard (run { cfg0 with preemptForEmergency := true } ue0 [trig idleData, ev (.emergencyPreempt { kind := .c, emergencyUpper := true })]).1.st.2.ongoing
  == some { kind := .c, emergencyUpper := true }
#guard (run cfg0 ue0 [trig idleData, ev (.emergencyPreempt { kind := .c, emergencyUpper := true })]).1.st.2.ongoing == some idleData

/-! ## Review fixes -/

-- F3: case h as CONTROL PLANE SERVICE REQUEST only in WB-N1 mode without a control plane only PDU session
#guard (Request.requestOf { kind := .h, cp := true }).cp
#guard !(Request.requestOf { kind := .h, cp := true, wbN1 := false }).cp
#guard !(Request.requestOf { kind := .h, cp := true, sessions := [{ id := 1, controlPlaneOnly := true }] }).cp
#guard (Request.requestOf { kind := .d, cp := true, wbN1 := false }).cp
-- F4: the counter is reset when the UE moves to 5GMM-DEREGISTERED
#guard attempts (run cfg0 { ue0 with serviceRequestAttempts := 3 } [ev .deregistered]) == 0
#guard attempts (run cfg0 { ue0 with serviceRequestAttempts := 3 } [trig idleData, ev .authenticationReject]) == 0
#guard attempts (run cfg0 { ue0 with serviceRequestAttempts := 3 } [ev .registrationCompleted]) == 0
#guard !t3517Running (run cfg0 ue0 [trig idleData, ev .deregistered])
#guard (run cfg0 ue0 [trig idleData, ev .deregistered]).1.st.2.ongoing == none
-- F5: the access barred indication does not select E-UTRA (emergency services fallback)
#guard !(run cfg0 ue0 [trig { kind := .h }, ev (.barred .category 4 false)]).2.contains (.inr .selectEutra)
-- F6: the interrupted request had pending uplink data: Follow-on request indicator
#guard (run cfg0 ue0 [trig idleData, ev .registrationTriggered]).2.contains (.inr .followOnRequestPending)
#guard !(run cfg0 ue0 [trig { kind := .c }, ev .registrationTriggered]).2.contains (.inr .followOnRequestPending)
-- F8: no failure indication when the UE attempts to select an E-UTRA cell
#guard (run cfg0 ue0 [trig { kind := .h }, ev .authenticationReject]).2.contains (.inr .informUpperLayersFailure)
#guard !(run cfg0 ue0 [trig { kind := .h } { eutraSelectionAttempted := true }, ev .authenticationReject]).2.contains (.inr .informUpperLayersFailure)
-- F12, F13: case m is "signalling" for a high priority UE unless chosen otherwise; elevated signalling wins
#guard st { kind := .m, highPriority := true } = some .signalling
#guard st { kind := .m, highPriority := true, mHighPriorityAccess := true } = some .highPriorityAccess
#guard st { kind := .c, highPriority := true, restrictedArea := true, elevatedSignalling := true } = some .elevatedSignalling
-- F16: case i with a pending payload of a data type
#guard (cpServiceRequest { kind := .i, cp := true, pendingPayload := some .sms, cpData := some { kind := .sms, size := 10 } }).ciot.isSome
#guard (cpServiceRequest { kind := .i, cp := true, cpData := some { kind := .sms, size := 10 } }).ciot.isNone
-- completion by the lower layers (clauses 5.6.1.4.1 and 5.6.1.4.2)
#guard stateOf cfg0 (run cfg0 { ue0 with serviceRequestAttempts := 3 } [trig { kind := .h }, ev .changedToS1Success]) == .registered .normalService
#guard !t3517Running (run cfg0 ue0 [trig { kind := .h }, ev .changedToS1Success])
#guard attempts (run cfg0 { ue0 with serviceRequestAttempts := 3 } [trig { kind := .h }, ev .changedToS1Success]) == 0
#guard (run cfg0 ue0 [trig { kind := .h }, ev .changedToS1Success]).1.st.2.ongoing == none
#guard !(run cfg0 ue0 [trig { kind := .h }, ev .changedToS1Success]).2.contains (.inr .disableN1)
#guard (run { cfg0 with singleRegistration := true } ue0 [trig { kind := .h }, ev .changedToS1Success]).2.contains (.inr .disableN1)
#guard !t3517Running (run cfg0 ue0 [trig idleData, ev .rrcReleasedCaseD])
#guard attempts (run cfg0 { ue0 with serviceRequestAttempts := 3 } [trig idleData, ev .rrcReleasedCaseD]) == 0
#guard t3517Running (run cfg0 ue0 [trig { idleData with kind := .e }, ev .rrcReleasedCaseD])

/-! ## The AMF -/

#guard amfOnRequest none (serviceRequest paging) == []
#guard amfOnRequest (some .akaAuthentication) (serviceRequest paging) == [.initiate .akaAuthentication]
#guard amfOnRequest (some .eapAuthentication) (serviceRequest { paging with nonCleartextIes := true })
  == [.processNasContainer, .initiate .eapAuthentication]

end FiveGLean.TS24501.MM.Svc.Tests
