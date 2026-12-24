/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.DeregUeProofs

/-!
# Executable runs of the UE-initiated de-registration

Toy values only: identities are short byte strings, T3521 lasts 5 ticks, T3519
lasts 7 ticks.
-/

namespace FiveGLean.TS24501.MM.Dereg.Ue.Tests

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM
open FiveGLean.TS24501.MM.Dereg.Ue

def acc0 : AccessData :=
  { state := .registered .normalService, updateStatus := .updated, guti := some [7],
    taiList := [[1]], lastVisitedTai := some [1], store := Store.empty }

def ue0 : UeMm :=
  { tg := acc0, ntg := { acc0 with state := .registered .normalService }, net := .plmn,
    ePlmns := [], eSnpns := [], usimValid3gpp := true, usimValidNon3gpp := true,
    usimValidNonEps := true, entryValid3gpp := true, entryValidNon3gpp := true, counters := {},
    counterMax := 3, registrationAttempts := 0, serviceRequestAttempts := 0, suci := none,
    forbiddenOnboarding := [], servingNet := [0x21] }

def noGuti : UeMm := { ue0 with tg := { acc0 with guti := none } }

def cfg : Config := { timers := fun t => if t == .t3519 then 7 else 5, freshSuci := fun _ => [0xAA] }

abbrev M := (ue cfg ue0).toMachine ExpiryOrder.canonical
abbrev M' (u : UeMm) (c : Config := cfg) := (ue c u).toMachine ExpiryOrder.canonical

def go (u : UeMm) (c : Config) (is : List (TInput In)) := (M' u c).run (M' u c).init is
def ticks (n : Nat) : List (TInput In) := List.replicate n .tick
def inp (i : In) : TInput In := .input i

def tgState (r : TState (UeMm × St) UeTimer × List Out) : UeState := (r.1.st.1.acc .threeGpp).state
def ntgState (r : TState (UeMm × St) UeTimer × List Out) : UeState := (r.1.st.1.acc .nonThreeGpp).state
def reqs (r : TState (UeMm × St) UeTimer × List Out) : Nat :=
  (r.2.filter fun o => match o with | .request _ => true | _ => false).length

/-! ## Normal de-registration: T3521, accept -/

def start := inp (.start {})
def r1 := go ue0 cfg [start]

#guard tgState r1 == .deregisteredInitiated
#guard r1.1.timers.isRunning .t3521
#guard reqs r1 == 1
#guard r1.2 == [.request ⟨.threeGpp, false, .guti [7], false, none, false⟩]

def r2 := go ue0 cfg [start, inp .dlAccept]
#guard tgState r2 == .deregistered .normalService
#guard !r2.1.timers.isRunning .t3521
#guard r2.2.contains (.releaseSessions .threeGpp)
#guard !r2.2.contains (.releaseSessions .nonThreeGpp)
#guard ntgState r2 == .registered .normalService

/-- Disabling of 5GS services: 5GMM-NULL. -/
def r3 := go ue0 cfg [inp (.start { disable5gs := true }), inp .dlAccept]
#guard tgState r3 == .null

/-- Both accesses. -/
def r4 := go ue0 cfg [inp (.start { scope := .both }), inp .dlAccept]
#guard tgState r4 == .deregistered .normalService
#guard ntgState r4 == .deregistered .normalService
#guard r4.2.contains (.releaseSessions .nonThreeGpp)

/-- Non-3GPP access only. -/
def r5 := go ue0 cfg [inp (.start { scope := .nonThreeGpp }), inp .dlAccept]
#guard tgState r5 == .registered .normalService
#guard ntgState r5 == .deregistered .normalService

/-- Single-registration mode and A/Gb or Iu mode. -/
def cfgDual : Config := { cfg with singleRegistration := true, supportsAGbIu := true }
def r6 := go ue0 cfgDual [start, inp .dlAccept]
#guard r6.2.contains .procedureAsDetachAccept
#guard r6.2.contains .disableN1Mode
def r6b := go ue0 cfgDual [inp (.start { tsorCmEnded := true }), inp .dlAccept]
#guard !r6b.2.contains .disableN1Mode
def r6c := go ue0 cfgDual [inp (.start { scope := .nonThreeGpp }), inp .dlAccept]
#guard !r6c.2.contains .procedureAsDetachAccept

/-! ## Identity and T3519 -/

#guard (go noGuti cfg [start]).2 == [.request ⟨.threeGpp, false, .suci [0xAA], false, none, false⟩]
#guard (go noGuti cfg [start]).1.timers.isRunning .t3519
#guard (go noGuti cfg [start]).1.st.1.suci == some [0xAA]
#guard (go noGuti cfg [inp (.start { suciValid := false })]).2 == [.request ⟨.threeGpp, false, .pei [], false, none, false⟩]
#guard !(go noGuti cfg [inp (.start { usimRemoval := true })]).1.timers.isRunning .t3519
def r7 := go noGuti cfg [start, inp .dlAccept]
#guard !r7.1.timers.isRunning .t3519
#guard r7.1.st.1.suci == none
-- A retransmission uses the stored SUCI.
#guard (go noGuti cfg ([start] ++ ticks 5)).2 == [.request ⟨.threeGpp, false, .suci [0xAA], false, none, false⟩, .request ⟨.threeGpp, false, .suci [0xAA], false, none, false⟩]
-- The NAS message container.
#guard (go ue0 cfg [inp (.start { idle := true, needsNonCleartext := true })]).2 ==
  [.request ⟨.threeGpp, false, .guti [7], true, none, false⟩]
#guard (go ue0 cfg [inp (.start { idle := true })]).2 == [.request ⟨.threeGpp, false, .guti [7], false, none, false⟩]
/-- The unavailability period. -/
def cfgUn : Config := { cfg with networkSupportsUnavailability := true }
#guard (go ue0 cfgUn [inp (.start { switchOff := true, unavailability := some 30, unableToStoreContexts := true })]).2
  == [.request ⟨.threeGpp, false, .guti [7], false, some 30, true⟩]
#guard (go ue0 cfgUn [inp (.start { unavailability := some 30, unableToStoreContexts := true })]).1.timers.isRunning .t3521
#guard (go ue0 cfg [inp (.start { unavailability := some 30, unableToStoreContexts := true })]).2
  == [.request ⟨.threeGpp, false, .guti [7], false, none, false⟩]
#guard (go ue0 cfgUn [inp (.start { unavailability := some 30, unableToStoreContexts := true, satelliteDiscontinuous := true })]).2
  == [.request ⟨.threeGpp, false, .guti [7], false, none, false⟩]

/-! ## Switch off -/

def s1 := go ue0 cfg [inp (.start { switchOff := true })]
#guard !s1.1.timers.isRunning .t3521
#guard s1.2 == [.request ⟨.threeGpp, true, .guti [7], false, none, false⟩, .switchOffWindow 5]
#guard tgState s1 == .deregisteredInitiated
def s2 := go ue0 cfg [inp (.start { switchOff := true }), inp .requestSent]
#guard s2.2.contains .mayPowerOff
#guard tgState s2 == .deregistered .normalService
def s3 := go ue0 cfg [inp (.start { switchOff := true }), inp .switchOffWindowExpired]
#guard s3.2.contains .localDeregistration
#guard tgState s3 == .deregistered .normalService
/-- USIM removal: "switch off" in the type, no power off. -/
def s4 := go ue0 cfg [inp (.start { usimRemoval := true }), inp .requestSent]
#guard !s4.2.contains .mayPowerOff
#guard !(go ue0 cfg [inp (.start { usimRemoval := true })]).1.timers.isRunning .t3521
#guard (go ue0 cfg [inp (.start { usimRemoval := true })]).2.contains (.request ⟨.threeGpp, true, .guti [7], false, none, false⟩)
-- Disabling of 5GS services is not NULL with "switch off".
#guard tgState (go ue0 cfg [inp (.start { switchOff := true, disable5gs := true }), inp .requestSent]) == .deregistered .normalService

/-! ## Start conditions -/

#guard (go { ue0 with tg := { acc0 with state := .deregistered .normalService } } cfg [start]).2 == []
#guard tgState (go { ue0 with tg := { acc0 with state := .registeredInitiated } } cfg [start]) == .deregisteredInitiated
#guard (go ue0 cfg [start, start]).2.length == 1
#guard (go ue0 { cfg with fiveGRg := true } [inp (.start { remainingAun3 := 2 })]).2 == []
#guard (go ue0 { cfg with fiveGRg := true } [inp (.start { remainingAun3 := 0 })]).2.length == 1
#guard (go ue0 { cfg with samePlmnBothAccesses := false } [inp (.start { scope := .both })]).2 == []

/-! ## T3521 expiry (case c) -/

/-- Four retransmissions, then local de-registration on the fifth expiry. -/
def e1 := go ue0 cfg ([start] ++ ticks 25)
#guard reqs e1 == 5
#guard e1.2.contains .localDeregistration
#guard tgState e1 == .deregistered .normalService
#guard e1.1.st.2.ongoing == none
def e2 := go ue0 cfg ([start] ++ ticks 19)
#guard reqs e2 == 4
#guard tgState e2 == .deregisteredInitiated
#guard e2.1.st.2.retx == 3
#guard tgState (go ue0 cfg ([inp (.start { disable5gs := true })] ++ ticks 25)) == .null
/-- The accept after two expiries. -/
def e3 := go ue0 cfg ([start] ++ ticks 10 ++ [inp .dlAccept] ++ ticks 30)
#guard reqs e3 == 3
#guard tgState e3 == .deregistered .normalService
/-- Annex C of TS 23.122: no retransmission. -/
def e4 := go ue0 cfg ([inp (.start { annexC := true, disable5gs := true })] ++ ticks 5)
#guard reqs e4 == 1
#guard e4.2.contains .releaseN1
#guard tgState e4 == .deregistered .normalService

/-! ## Lower layer failure (case a) -/

def a1 := go ue0 cfg [start, inp .lowerLayerFailure]
#guard tgState a1 == .deregistered .normalService
#guard !a1.1.timers.isRunning .t3521
#guard tgState (go ue0 cfg [inp (.start { disable5gs := true }), inp .lowerLayerFailure]) == .null

/-! ## Barring (cases b and ba) -/

def b1 := go ue0 cfg [start, inp (.barred .category 3 false)]
#guard tgState b1 == .registered .normalService
#guard !b1.1.timers.isRunning .t3521
#guard b1.1.st.2.waitingBarring.isSome
def b2 := go ue0 cfg [start, inp (.barred .category 3 false), inp .barringAlleviated]
#guard tgState b2 == .deregisteredInitiated
#guard reqs b2 == 2
#guard tgState (go ue0 cfg [start, inp (.barred .category 3 false), inp .implementationTime]) == .deregistered .normalService
#guard tgState (go ue0 { cfg with localDeregImmediate := true } [start, inp (.barred .category 3 false)]) == .deregistered .normalService
-- Case ba with the request sent: as case a.
#guard tgState (go ue0 cfg [start, inp (.barred .allExcept0 3 true)]) == .deregistered .normalService
#guard tgState (go ue0 cfg [start, inp (.barred .allExcept0 3 false)]) == .registered .normalService
-- Category 0 is not barred by `allExcept0`.
#guard tgState (go ue0 cfg [start, inp (.barred .allExcept0 0 true)]) == .deregisteredInitiated

/-! ## Collisions (cases d and e) -/

def netReq (reReg : Bool) (target : Net.Target) (cause : Option Nat := none) : In :=
  .dlDeregistrationRequest { reReg := reReg, target := target, cause := cause }
def d1 := go ue0 cfg [inp (.start { switchOff := true }), inp (netReq true .both)]
#guard d1.2 == [.request ⟨.threeGpp, true, .guti [7], false, none, false⟩, .switchOffWindow 5]
#guard tgState d1 == .deregisteredInitiated
/-- Same access type: no registration; the UE's own procedure waits for its ACCEPT. -/
def d2 := go ue0 cfg [start, inp (netReq true .threeGpp)]
#guard d2.2.contains (.network .sendAccept)
#guard tgState d2 == .deregistered .normalService
#guard d2.1.timers.isRunning .t3521
#guard !d2.2.contains (.initialRegistration .nonThreeGpp)
#guard !d2.2.contains (.network (.afterReleaseInitialRegistration [.threeGpp]))
#guard !(go ue0 cfg [start, inp (netReq true .threeGpp), inp .dlAccept]).1.timers.isRunning .t3521
/-- Different access type: initial registration for the access only indicated by the network. -/
def d3 := go ue0 cfg [start, inp (netReq true .both)]
#guard d3.2.contains (.initialRegistration .nonThreeGpp)
#guard !d3.2.contains (.initialRegistration .threeGpp)
#guard ntgState d3 == .deregistered .normalService
def d4 := go ue0 cfg [start, inp (netReq false .both)]
#guard !d4.2.contains (.initialRegistration .nonThreeGpp)
/-- The 5GMM cause of the network request is acted upon (#11: PLMN-SEARCH, kept
when the UE's own procedure completes). -/
def d5 := go ue0 cfg [start, inp (netReq false .threeGpp (some 11))]
#guard tgState d5 == .deregistered .plmnSearch
#guard tgState (go ue0 cfg [start, inp (netReq false .threeGpp (some 11)), inp .dlAccept]) == .deregistered .plmnSearch
def e5 := go ue0 cfg [start, inp (.commonMessage .configurationUpdateCommand)]
#guard e5.2.length == 1 && tgState e5 == .deregisteredInitiated
#guard (go ue0 cfg [start, inp (.commonMessage .other)]).2.contains .continueCommonProcedure
#guard !(go ue0 cfg [inp (.start { switchOff := true }), inp (.commonMessage .other)]).2.contains .continueCommonProcedure
#guard !(go ue0 cfg [start, inp (.commonMessage .serviceLevelAaTransport)]).2.contains .continueCommonProcedure

/-! ## TAI change, transmission failure, RRC suspension (cases f, g, h, i) -/

def f1 := go ue0 cfg [start, inp (.taiChanged false)]
#guard f1.2.contains .mobilityRegistrationFirst
#guard tgState f1 == .registered .normalService
#guard !f1.1.timers.isRunning .t3521
def f2 := go ue0 cfg [start, inp (.taiChanged false), inp .registrationCompleted]
#guard tgState f2 == .deregisteredInitiated
#guard reqs f2 == 2
#guard tgState (go ue0 cfg [start, inp (.taiChanged true)]) == .deregisteredInitiated
#guard tgState (go ue0 cfg [inp (.start { usimRemoval := true }), inp (.taiChanged false)]) == .deregistered .normalService
#guard tgState (go ue0 cfg [inp (.start { tsorCmEnded := true }), inp (.taiChanged false)]) == .deregistered .normalService
#guard tgState (go ue0 cfg [inp (.start { switchOff := true }), inp (.taiChanged false)]) == .deregistered .normalService
def g1 := go ue0 cfg [start, inp (.transmissionFailure true false)]
#guard g1.2.contains .mobilityRegistrationFirst
/-- Still in the TAI list, or no change: restart. -/
def g2 := go ue0 cfg [start, inp (.transmissionFailure true true)]
#guard reqs g2 == 2 && tgState g2 == .deregisteredInitiated && g2.1.timers.isRunning .t3521
def g3 := go ue0 cfg [start, inp (.transmissionFailure false false)]
#guard reqs g3 == 2 && g3.1.st.2.retx == 0
#guard tgState (go ue0 cfg [inp (.start { usimRemoval := true }), inp (.transmissionFailure true false)]) == .deregistered .normalService
def i1 := go ue0 cfg [start, inp .rrcSuspended]
#guard !i1.1.timers.isRunning .t3521
#guard reqs i1 == 1
def i2 := go ue0 cfg [start, inp .rrcSuspended, inp .implementationTime]
#guard reqs i2 == 2 && tgState i2 == .deregisteredInitiated
#guard tgState (go ue0 { cfg with stillNeeded := fun _ _ => false } [start, inp .rrcSuspended, inp .implementationTime]) == .registered .normalService
def i3 := go ue0 cfg [inp (.start { switchOff := true }), inp .rrcSuspended, inp .implementationTime]
#guard tgState i3 == .deregistered .normalService
#guard tgState (go ue0 { cfg with localDeregImmediate := true } [inp (.start { switchOff := true }), inp .rrcSuspended]) == .deregistered .normalService

/-! ## Emergency PDU session (clause 5.5.2.1) -/

def m1 := go ue0 cfg [start, inp .emergencyPduRequested]
#guard m1.2.contains .registerForEmergency && tgState m1 == .deregistered .normalService
#guard !(go ue0 cfg [inp (.start { switchOff := true }), inp .emergencyPduRequested]).2.contains .registerForEmergency

/-! ## Triggers -/

#guard Trigger.invoked {} {} .switchOff
#guard Trigger.invoked {} {} .usimRemoval
#guard !Trigger.invoked {} { registeredEmergency := true } .emergencyNoLongerRequired
#guard Trigger.invoked { deregAfterEmergency := true } { registeredEmergency := true } .emergencyNoLongerRequired
#guard !Trigger.invoked { deregAfterEmergency := true } { registeredEmergency := true, inSuitableCell := false } .emergencyNoLongerRequired
#guard Trigger.invoked {} { registeredOnboarding := true, entriesConfigured := true } .onboardingConfigured
#guard !Trigger.invoked {} { connected := false, sorConditions := true } .sorHigherPriority
#guard Trigger.invoked {} { connected := true, sorConditions := true } .sorHigherPriority
#guard Trigger.invoked {} { registeredDisaster := true, indicationDisabled := true } .disasterRoamingDisabled
#guard (Trigger.req .threeGpp .sorHigherPriority).annexC
#guard (Trigger.req .threeGpp .usimRemoval).usimRemoval

/-! ## The AMF side -/

open Amf in
def m : ReqMsg := ⟨.threeGpp, false, .guti [7], false, none, false⟩

open Amf in
section
#guard (onRequest .normal true {} m).2 == [.triggerSmfLocalRelease .threeGpp, .markInactive .threeGpp, .accept]
#guard (onRequest .normal true {} m).1.tg == .deregistered
#guard (onRequest .normal true {} m).1.ntg == .registered
#guard (onRequest .normal true { radioCapability := some [1] } m).1.radioCapability == none
#guard (onRequest .normal true { radioCapability := some [1] } { m with scope := .nonThreeGpp }).1.radioCapability == some [1]
#guard (onRequest .normal true {} { m with switchOff := true }).2 == [.triggerSmfLocalRelease .threeGpp, .markInactive .threeGpp]
#guard (onRequest .normal true {} { m with scope := .both }).1.ntg == .deregistered
#guard (onRequest .snpnLocalNoSubscription true {} m).2 == [.accept, .deregistrationRequest 74]
#guard (onRequest .snpnGlobalNoSubscription true {} m).2 == [.accept, .deregistrationRequest 75]
#guard (onRequest .cagNotAllowed true {} m).2 == [.accept, .deregistrationRequest 76]
#guard (onRequest .cagNotAllowed false {} m).2 == [.accept, .asNetworkInitiatedBulletG]
#guard (onRequest .nonCagOnlyCag true {} m).2 == [.accept, .deregistrationRequest 76]
#guard (onRequest .nonCagOnlyCag false {} m).2 == [.accept, .asNetworkInitiatedBulletG]
#guard (onRequest .snpnLocalNoSubscription true {} { m with switchOff := true }).2.contains .accept == false
#guard (onRequest .snpnLocalNoSubscription true {} { m with switchOff := true }).1.tg == .deregistered
#guard (onRequest .snpnLocalNoSubscription true {} m).1.tg == .deregisteredInitiated
-- Registration collision.
#guard (onRegistration (onRequest .cagNotAllowed true {} m).1 true).2 == [.abortDeregistration, .progressRegistration]
#guard (onRegistration (onRequest .cagNotAllowed true {} m).1 true).1.tg == .registered
#guard (onRegistration (onRequest .cagNotAllowed true {} m).1 false).2 == []
#guard (onRegistration (onRequest .normal true {} m).1 true).2 == []
#guard !mayRequestDeregistration true && mayRequestDeregistration false
#guard provideNonThreeGppTimer {} == .nonThreeGppTimer 3240
#guard requestDeregistration true true .threeGpp == [.smfReleaseNonEmergency]
#guard requestDeregistration false true .both == [.invokeNetworkInitiated true .both]
-- F5: the ACCEPT is also sent in the abnormal cells (literal reading); alternative reading.
#guard (onRequest .snpnLocalNoSubscription true {} m).2 == [.accept, .deregistrationRequest 74]
#guard (onRequestWith false .snpnLocalNoSubscription true {} m).2 == [.deregistrationRequest 74]
#guard (onRequest .cagNotAllowed false {} m).2 == [.accept, .asNetworkInitiatedBulletG]
-- F4: MA PDU sessions and MBS, AMF side.
def ssAll : Sessions := { maBoth := true, maOnlyTg := true, mbsPdu := true, mbsMa := true }
#guard (onRequest .normal true { ({} : St) with sessions := ssAll } m).2 ==
  [.triggerSmfLocalRelease .threeGpp, .smfRemoveFromMbs .threeGpp, .triggerSmfReleaseUserPlane .threeGpp,
   .triggerSmfLocalReleaseMa .threeGpp, .markInactive .threeGpp, .accept]
#guard (onRequest .normal true { ({} : St) with sessions := { maPdnConn := true } } { m with scope := .nonThreeGpp }).2 ==
  [.triggerSmfLocalRelease .nonThreeGpp, .triggerSmfReleaseUserPlane .nonThreeGpp, .markInactive .nonThreeGpp, .accept]
-- F3
#guard provideNonThreeGppTimer { nonThreeGppTimer := 60 } == .nonThreeGppTimer 60
#guard netChoice false == .local && netChoice true == .networkInitiated
end

/-- F4: UE side, MA PDU sessions and multicast MBS sessions. -/
def cfgSs : Config := { cfg with sessions := { maBoth := true, maOnlyTg := true, mbsPdu := true, mbsMa := true } }
#guard (go ue0 cfgSs [inp (.start {}), inp .dlAccept]).2 ==
  [.request ⟨.threeGpp, false, .guti [7], false, none, false⟩, .releaseSessions .threeGpp, .leaveMulticast .threeGpp false,
   .releaseMaUserPlane .threeGpp, .releaseMaSession .threeGpp, .leaveMulticast .threeGpp true]
-- F6/F7/F8: final states.
def cfgDualMode : Config := { cfg with n1ModeOnly := false }
#guard tgState (go ue0 cfgDualMode [inp (.start { disable5gs := true }), inp .dlAccept]) == .deregistered .normalService
#guard tgState (go ue0 cfg [inp (.start { disable5gs := true }), inp .dlAccept]) == .null
#guard tgState (go ue0 cfg [inp (.start { disable5gs := true, switchOff := true }), inp .lowerLayerFailure]) == .null
#guard tgState (go ue0 cfg [inp (.start { disable5gs := true, tsorCmEnded := true }), inp (.taiChanged false)]) == .deregistered .normalService
-- V4 F7: USIM removal always indicates "switch off".
#guard (go ue0 cfgUn [inp (.start { usimRemoval := true, unavailability := some 30, unableToStoreContexts := true })]).2.contains (.request ⟨.threeGpp, true, .guti [7], false, none, false⟩)
-- V4 F13: re-initiation after the registration needs no "still needed".
def cfgNo : Config := { cfg with stillNeeded := fun _ _ => false }
#guard (go ue0 cfgNo [inp (.start {}), inp (.taiChanged false), inp .registrationCompleted]).1.timers.isRunning .t3521
-- V4 F14: emergency PDU session while the de-registration is postponed.
#guard (go ue0 cfg [inp (.start {}), inp (.taiChanged false), inp .emergencyPduRequested]).2.contains .registerForEmergency
-- F10
#guard Trigger.invoked {} { disasterOver3gpp := true, nonThreeGppOtherPlmn := true } .disasterRoamingElsewhere
#guard !Trigger.invoked {} { disasterOver3gpp := true } .disasterRoamingElsewhere
#guard (Trigger.req .threeGpp .disasterRoamingElsewhere).scope == .threeGpp

end FiveGLean.TS24501.MM.Dereg.Ue.Tests
