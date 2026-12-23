/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.GeneralProofs

/-!
# Executable runs of the general 5GMM aspects (clauses 5.3.2 to 5.3.9)

Toy values: T3512 lasts 10 ticks, T3324 5 ticks, the non-3GPP timers 6 ticks.
-/

namespace FiveGLean.TS24501.MM.General.Tests

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM

/-! ## Identification -/

#guard suciForm .gci == .nai
#guard suciForm .imsi == .imsiBased
#guard suciScheme {} == .protectedScheme
#guard suciScheme { keyProvisioned := false } == .nullScheme
#guard suciScheme { nullConfigured := true } == .nullScheme
#guard suciScheme { emergencyRegistrationNeeded := true, usimValidAfterFailure := true } == .nullScheme
#guard suciScheme { emergencyRegistrationNeeded := true } == .protectedScheme
#guard suciScheme { emergencyDeregistrationNeeded := true } == .nullScheme
#guard suciScheme { emergencyDeregistrationNeeded := true, validGuti := true } == .protectedScheme
#guard suciScheme { emergencyIdentityRequest := true } == .nullScheme
#guard suciScheme { snpnMode := true, nullConfigured := true, anonymousConfigured := true } == .anonymous
#guard suciScheme { snpnMode := true, nullConfigured := true, anonymousConfigured := true, emergencyRegistrationNeeded := true } == .nullScheme
#guard suciScheme { snpnMode := true, onboarding := true, keyProvisioned := false } == .nullScheme
#guard suciScheme { snpnMode := true, onboarding := true, emergencyDeregistrationNeeded := true } == .protectedScheme
#guard Device.suciScheme (.rgForAun3 false) {} == some .nullScheme
#guard Device.suciScheme (.rgForAun3 true) {} == none
#guard Device.suciScheme .wagfForN5gc {} == some .nullScheme

#guard pei {} == .imei
#guard pei { supports3gpp := false } == .eui64
#guard pei { supports3gpp := false, hasImei := false } == .eui64
#guard pei { supports3gpp := false, isRg := true } == .imei
#guard pei { supports3gpp := false, isRg := true, hasImei := false } == .mac (some .noRestrictions)
#guard pei { device := .rgForAun3 false } == .mac (some .noRestrictions)
#guard pei { device := .rgForAun3 false, aun3Restriction := .notUsable } == .mac (some .notUsable)
#guard pei { device := .wagfForFnRg } == .mac (some .noRestrictions)
#guard pei { device := .wagfForFnRg, macOk := false } == .mac (some .notUsable)
#guard pei { device := .wagfForN5gc } == .mac (some .noRestrictions)
#guard pei { device := .wagfForN5gc, n5gcEui64 := true } == .eui64
#guard includesMacPei { device := .wagfForFnRg } .emergencyRegistration == false
#guard includesMacPei { device := .wagfForFnRg } .securityModeComplete == true
#guard includesMacPei { device := .rgForAun3 false } .emergencyRegistration == true
#guard includesMacPei { isRg := true, hasImei := false } .emergencyRegistration == true
#guard includesMacPei { isRg := true } .emergencyRegistration == false
#guard includesMacPei {} .identityResponse == false
#guard includesMacPei { device := .wagfForN5gc } .identityResponse == false
#guard macAddressValid .crg .cableModem == true
#guard macAddressValid .crg .manufacturerPermanent == false
#guard macAddressValid .fnRg .other == false
#guard peisSeparate [(1, [1]), (2, [2])] == true
#guard peisSeparate [(1, [1]), (2, [1])] == false
#guard peiFor [(1, [9])] 1 [7] == some [9]
#guard peiFor [(1, [9])] 2 [7] == some [7]
#guard peiFor [(1, [9])] 2 [9] == none
#guard peiUsable [(1, [9])] 2 [9] == false
#guard peiUsable [(1, [9])] 1 [9] == true

#guard convertDecoratedNai "home.example!user@other.example" == some "user@home.example"
#guard convertDecoratedNai "user@other.example" == none
#guard twifSupi "h!u@o" == some (.networkSpecific, "u@h")

/-! ## 5G-GUTI and TAI list -/

#guard assignNewGuti false false .initialRegistration == true
#guard assignNewGuti false false .periodicRegistrationUpdate == false
#guard assignNewGuti true false .periodicRegistrationUpdate == true
#guard assignNewGuti false false .genericUeConfigUpdate == true
#guard assignNewGuti false true .connectionSuspend == true
#guard assignNewGuti false false .connectionSuspend == false
#guard assignNewGuti false true .connectionRelease == true
#guard assignNewGuti false false .connectionRelease == false

def acc0 : AccessData :=
  { state := .registered .normalService, updateStatus := .updated, guti := some [7],
    taiList := [[1], [2]], lastVisitedTai := some [1], store := Store.empty }

def ue0 : UeMm :=
  { tg := acc0, ntg := acc0, net := .plmn, ePlmns := [], eSnpns := [], usimValid3gpp := true,
    usimValidNon3gpp := true, usimValidNonEps := true, entryValid3gpp := true,
    entryValidNon3gpp := true, counters := {}, counterMax := 3, registrationAttempts := 2,
    serviceRequestAttempts := 1, suci := none, forbiddenOnboarding := [], servingNet := [0x21] }

#guard (deleteGuti ue0 .threeGpp true).tg.guti == some [7]
#guard (deleteGuti ue0 .threeGpp false).tg.guti == none
#guard (deleteGuti ue0 .threeGpp false).ntg.guti == some [7]

-- TAI [1] and [2] are applicable; [3] is not; [2] is in NB-N1 mode.
def ap : Bytes → Bool := fun t => t != [3]
def nbf : Bytes → Bool := fun t => t == [2]

#guard genTaiList ap nbf false [[1], [2], [3], [4]] == [[1], [4]]
#guard genTaiList ap nbf true [[1], [2], [3], [4]] == [[2]]
#guard allocateTaiList (genTaiList ap nbf true [[1], [3]]) == none
#guard allocateTaiList [[1]] == some [[1]]
#guard (deleteTaiList ue0 .threeGpp).tg.taiList == []

/-! ## MICO mode -/

#guard mayRequestMico {} == true
#guard mayRequestMico { access := .nonThreeGpp } == false
#guard mayRequestMico { emergencyInitialReg := true } == false
#guard mayRequestMico { emergencyPduInitialReg := true } == false
#guard mayRequestMico { emergencyPduAttemptingUpdate := true } == false
#guard mayRequestMico { updateWithEmergencyPdu := true } == false
#guard mayRequestMico { callbackWaitElapsed := false } == true
#guard micoRequestAdvisable { callbackWaitElapsed := false } == false
#guard micoRequestAdvisable {} == true
#guard mkMicoRequest {} (some 5) (some 20) true
  == { mico := true, activeTime := some 5, requestedT3512 := some 20, strictSupport := true }
#guard mkMicoRequest {} none (some 20) false == { mico := true }
#guard mkMicoRequest { access := .nonThreeGpp } (some 5) none false == {}

def req1 : MicoRequest := { mico := true, activeTime := some 5, requestedT3512 := some 20, strictSupport := true }

#guard amfMicoAnswer req1 true (some 5) true true
  == { mico := true, t3324 := some 5, allPlmnRegArea := false, strictlyPeriodic := true }
#guard amfMicoAnswer { mico := true } true none true false
  == { mico := true, t3324 := none, allPlmnRegArea := true, strictlyPeriodic := false }
#guard amfMicoAnswer { mico := true } true none false true
  == { mico := true, t3324 := none, allPlmnRegArea := false, strictlyPeriodic := false }
#guard amfMicoAnswer req1 false (some 5) true true == {}
#guard amfT3512 req1 { mico := true, t3324 := some 5 } 30 == 20
#guard amfT3512 req1 { mico := true } 30 == 20
#guard amfT3512 req1 { mico := true } 30 false == 30
#guard amfT3512 { mico := true, requestedT3512 := some 20 } { mico := true } 30 == 30
#guard amfMicoAnswer req1 true (some 5) true true true
  == { mico := true, t3324 := some 5, allPlmnRegArea := true, strictlyPeriodic := true }

/-! ## Timers -/

#guard (T3512Val.value 0).active == none
#guard T3512Val.deactivated.active == none
#guard (T3512Val.value 9).active == some 9
#guard applyT3512 (some 4) none == some 4
#guard applyT3512 (some 4) (some (.value 0)) == none
#guard mobileReachableValue false 100 240 == 340
#guard mobileReachableValue true 100 240 == 100
#guard nonThreeGppTimersOk 10 6 == true
#guard nonThreeGppTimersOk 6 6 == false
#guard (T3502St.onAccept {} (some 30)).value == some 30
#guard ((T3502St.onRejectOrNewNetwork {} (.reject (some 30) true)).onRejectOrNewNetwork .newNetwork).value == none
#guard (T3502St.onRejectOrNewNetwork {} (.reject (some 30) false)).value == none
#guard (T3502St.onRejectOrNewNetwork { value := some 50 } (.reject (some 30) false)).value == none
#guard (T3502St.onRejectOrNewNetwork { value := some 50, fromReject := true }
  (.reject (some 30) false)).value == some 50
#guard (T3502St.onRejectOrNewNetwork { value := some 50 } (.reject none false)).value == some 50
#guard (T3502St.current {} 720) == 720

/-! ## Congestion control -/

#guard CongReq.emergencyServices.shouldNotReject == true
#guard CongReq.other.shouldNotReject == false
#guard amfMayReject true false .deregistration == false
#guard amfMayReject true true .deregistration == true
#guard amfMayReject true false .other == true
#guard amfMayReject false false .other == false
#guard congestionReject false 74 60 == { cause := 22, t3346 := some 60 }
#guard congestionReject true 74 60 == { cause := 74, t3346 := none }
#guard congestionReject true 22 60 == { cause := 74, t3346 := none }
#guard congestionReject true 74 60 false == { cause := 22, t3346 := some 60 }
#guard congestionReject false 74 60 true false == { cause := 22, t3346 := none }
#guard t3346Spread 60 3 2 == 66
#guard t3346Accesses .threeGpp true == [.threeGpp, .nonThreeGpp]
#guard t3346Accesses .nonThreeGpp false == [.nonThreeGpp]
#guard t3346Restart 100 (some 30) == some 70
#guard t3346Restart 100 (some 100) == none
#guard t3346Restart 100 none == some 100

/-! ## The UE machine -/

def ucfg : UeCfg := { nonDeregTicks := 6 }

abbrev UM (c : UeCfg := ucfg) (u : UeMm := ue0) := (ue c u).toMachine ExpiryOrder.canonical

def ugo (is : List (TInput UeIn)) (c : UeCfg := ucfg) (u : UeMm := ue0) :=
  (UM c u).run (UM c u).init is

def uin (i : UeIn) : TInput UeIn := .input i
def uticks (n : Nat) : List (TInput UeIn) := List.replicate n .tick

def micoAns : MicoAnswer := { mico := true, t3324 := some 5 }

/-- Registration accepted with T3512 = 10: after the connection is released T3512 and
T3324 run; at the expiry of T3324 in NORMAL-SERVICE the UE may enter
NO-CELL-AVAILABLE with MICO, resetting the counters. -/
def u1 := ugo ([uin (.regAccepted (some micoAns) (some (.value 10)) false),
  uin (.modeChange .threeGpp .connected), uin (.modeChange .threeGpp .idle)] ++ uticks 5)

#guard u1.1.st.mico.active == true
#guard (u1.1.st.u.acc .threeGpp).state == .registered .noCellAvailable
#guard u1.1.st.u.registrationAttempts == 0
#guard u1.1.st.u.serviceRequestAttempts == 0
#guard u1.1.timers.remaining .t3512 == some 5
#guard u1.2 == [.micoActivated]

/-- T3324 is stopped when the UE enters 5GMM-CONNECTED mode. -/
def u2 := ugo [uin (.regAccepted (some micoAns) (some (.value 10)) false),
  uin (.modeChange .threeGpp .connected), uin (.modeChange .threeGpp .idle),
  uin (.modeChange .threeGpp .connected)]

#guard u2.1.timers.remaining .t3324 == none
#guard u2.1.timers.remaining .t3512 == none

/-- Periodic registration: T3512 expires in 5GMM-IDLE mode. -/
def u3 := ugo ([uin (.regAccepted none (some (.value 3)) false),
  uin (.modeChange .threeGpp .connected), uin (.modeChange .threeGpp .idle)] ++ uticks 3)

#guard u3.2 == [.periodicRegistration]

/-- The periodic registration update is delayed while the UE is not in NORMAL-SERVICE
or NON-ALLOWED-SERVICE. -/
def u4 := ugo ([uin (.regAccepted none (some (.value 3)) false),
  uin (.modeChange .threeGpp .connected), uin (.stateChange (.registered .plmnSearch)),
  uin (.modeChange .threeGpp .idle)] ++ uticks 3 ++ [uin (.stateChange (.registered .normalService))])

#guard u4.2 == [.periodicRegistration]

/-- With the strictly periodic registration timer T3512 is not touched by the mode
changes and is restarted when it expires in connected mode. -/
def strictAns : MicoAnswer := { mico := true, strictlyPeriodic := true }
def u5 := ugo ([uin (.regAccepted (some strictAns) (some (.value 4)) false),
  uin (.modeChange .threeGpp .connected)] ++ uticks 4)

#guard u5.2 == []
#guard u5.1.timers.remaining .t3512 == some 4

/-- An emergency PDU session disables MICO mode and stops T3512. -/
def u6 := ugo [uin (.regAccepted (some strictAns) (some (.value 4)) false),
  uin .emergencyPduEstablished]

#guard u6.1.st.mico == {}
#guard u6.1.timers.remaining .t3512 == none
#guard u6.2 == [.micoDeactivated]

/-- After an emergency PDU session the strictly periodic indication of a later
registration is applied as received. -/
def u6b := ugo [uin (.regAccepted (some strictAns) (some (.value 4)) false),
  uin .emergencyPduEstablished, uin (.regAccepted (some strictAns) (some (.value 4)) false)]

#guard u6b.1.st.mico.strict == true
#guard u6b.1.timers.remaining .t3512 == some 4

/-- A UE registered for emergency services de-registers locally at T3512 expiry. -/
def u7 := ugo ([uin (.regAccepted none (some (.value 2)) true)] ++ uticks 0 ++
  [uin (.modeChange .threeGpp .connected), uin (.modeChange .threeGpp .idle)] ++ uticks 2)

#guard u7.2 == [.localDeregister]
#guard (u7.1.st.u.acc .threeGpp).state == .deregistered .limitedService

/-- Non-3GPP: the de-registration timer runs after the release and its expiry
de-registers the UE over non-3GPP access. -/
def u8 := ugo ([uin (.modeChange .nonThreeGpp .connected), uin (.modeChange .nonThreeGpp .idle)]
  ++ uticks 6)

#guard u8.2 == [.nonThreeGppDeregistered]
#guard (u8.1.st.u.acc .nonThreeGpp).state == .deregistered .normalService

def u9 := ugo [uin (.modeChange .nonThreeGpp .connected), uin (.modeChange .nonThreeGpp .idle),
  uin (.modeChange .nonThreeGpp .connected)]

#guard u9.1.timers.remaining .nonThreeGppDereg == none

/-- T3346: applies to both accesses, is stopped by paging, and a change of the
registration area changes the update status. -/
def u10 := ugo [uin (.t3346Received 20 true)]

#guard u10.2 == [.t3346Applies [.threeGpp, .nonThreeGpp]]
#guard u10.1.timers.remaining .t3346 == some 20

def u11 := ugo [uin (.t3346Received 20 true), uin (.pagingOrNotification true)]

#guard u11.1.timers.remaining .t3346 == none
#guard u11.2 == [.t3346Applies [.threeGpp, .nonThreeGpp], .respondToPaging]

def u12 := ugo [uin (.t3346Received 20 false), uin (.pagingOrNotification false)]

#guard u12.1.timers.remaining .t3346 == some 20

def u13 := ugo [uin (.t3346Received 20 false), uin .regAreaChange]

#guard (u13.1.st.u.acc .threeGpp).updateStatus == .notUpdated
#guard (u13.1.st.u.acc .threeGpp).state == .registered .attemptingRegistrationUpdate

def u14 := ugo [uin (.t3346Received 20 false), uin (.initiateInPlmn false)]

#guard u14.1.timers.remaining .t3346 == none

def u15 := ugo [uin (.switchedOn 100 (some 30))]

#guard u15.1.timers.remaining .t3346 == some 70

/-! ## The AMF machine -/

abbrev AM (c : AmfCfg := {}) (s : AmfSt := {}) := (amf c s).toMachine ExpiryOrder.canonical

def ago (is : List (TInput AmfIn)) (c : AmfCfg := {}) (s : AmfSt := {}) :=
  (AM c s).run (AM c s).init is

def ain (i : AmfIn) : TInput AmfIn := .input i
def atcks (n : Nat) : List (TInput AmfIn) := List.replicate n .tick

def acfg : AmfCfg := { mobileReachableDelta := 4, implicitValue := 3, nonImplicitValue := 8 }

/-- Release of the connection of a UE without MICO: the mobile reachable timer (T3512
plus the delta) runs and then the implicit de-registration timer. -/
def a1 := ago ([ain (.regCompleted none 10 false), ain .pagingResponse,
  ain (.connEstablished .threeGpp), ain (.connReleased .threeGpp)] ++ atcks 14)
  acfg

#guard a1.2 == [.consideredReachable true, .assignNewGuti, .stopPaging]
#guard a1.1.timers.remaining .implicitDereg == some 3

def a2 := ago ([ain (.regCompleted none 10 false), ain .pagingResponse,
  ain (.connEstablished .threeGpp), ain (.connReleased .threeGpp)] ++ atcks 17)
  acfg

#guard a2.1.st.reg3 == false
#guard a2.2 == [.consideredReachable true, .assignNewGuti, .stopPaging, .implicitDeregister .threeGpp]

/-- A connection established stops the three timers. -/
def a3 := ago [ain (.regCompleted none 10 false), ain (.connReleased .threeGpp),
  ain (.connEstablished .threeGpp)] acfg

#guard a3.1.timers.remaining .mobileReachable == none

/-- Emergency: the mobile reachable timer equals T3512 and its expiry de-registers
locally. -/
def a4 := ago ([ain (.regCompleted none 10 true), ain .pagingResponse,
  ain (.connReleased .threeGpp)] ++ atcks 10) acfg

#guard a4.2 == [.assignNewGuti, .localDeregister]

/-- MICO with an active time: the UE is reachable while the active timer runs, the
implicit de-registration timer starts at the release. -/
def a5 := ago ([ain (.regCompleted (some { mico := true, t3324 := some 4 }) 10 false),
  ain .pagingResponse, ain (.connReleased .threeGpp)] ++ atcks 4) { acfg with implicitValue := 6 }

#guard a5.2 == [.consideredReachable true, .assignNewGuti, .consideredReachable false]
#guard a5.1.timers.remaining .implicitDereg == some 2

/-- A connection not established in response to paging: no new 5G-GUTI is required at
its release. -/
def a9 := ago ([ain (.regCompleted none 10 false), ain (.connReleased .threeGpp)] ++ atcks 1) acfg

#guard a9.2 == []

/-- A UE in MICO mode: the mobile reachable timer is started at the release only when
the AMF option is set. -/
def a10 (opt : Bool) := ago [ain (.regCompleted (some { mico := true, t3324 := some 4 }) 10 false),
  ain (.connReleased .threeGpp)] { acfg with mobileReachableWithMico := opt }

#guard (a10 false).1.timers.remaining .mobileReachable == none
#guard (a10 true).1.timers.remaining .mobileReachable == some 14

/-- Strictly periodic monitoring timer: restarted when it expires with the connection
established. Not touched by the release. -/
def a6 := ago ([ain (.regCompleted (some { mico := true, strictlyPeriodic := true }) 5 false),
  ain (.connEstablished .threeGpp)] ++ atcks 5) acfg

#guard a6.1.timers.remaining .strictlyPeriodic == some 5

def a7 := ago ([ain (.regCompleted (some { mico := true, strictlyPeriodic := true }) 5 false),
  ain (.connEstablished .threeGpp), ain (.connReleased .threeGpp)] ++ atcks 5) acfg

#guard a7.1.timers.remaining .implicitDereg == some 3

/-- Non-3GPP implicit de-registration timer. -/
def a8 := ago ([ain (.connReleased .nonThreeGpp)] ++ atcks 8) acfg { regN := true }

#guard a8.1.st.regN == false
#guard a8.2 == [.implicitDeregister .nonThreeGpp]

end FiveGLean.TS24501.MM.General.Tests
