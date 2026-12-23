/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.Gen2UnavailProofs

/-!
# Executable runs of the unavailability period
-/

namespace FiveGLean.TS24501.MM.Gen2.Unavail.Tests

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM
open FiveGLean.TS24501.MM.Gen2.Unavail

def acc0 : AccessData :=
  { state := .registered .normalService, updateStatus := .updated, guti := some [7],
    taiList := [[1]], lastVisitedTai := some [1], store := Store.empty }

def ue0 : UeMm :=
  { tg := acc0, ntg := { acc0 with state := .deregistered .normalService }, net := .plmn,
    ePlmns := [[9]], eSnpns := [], usimValid3gpp := true, usimValidNon3gpp := true,
    usimValidNonEps := true, entryValid3gpp := true, entryValidNon3gpp := true, counters := {},
    counterMax := 3, registrationAttempts := 4, serviceRequestAttempts := 2, suci := some [5],
    forbiddenOnboarding := [], servingNet := [0x21] }

def s0 : Un := { ue := ue0, running := ["T3512", "T3510", "T3346", "slice-deregistration-inactivity", "T3521"] }

-- AMF
#guard mayStoreContext true true false && !mayStoreContext true true true
#guard (amfProvides true true true { duration := some 5 }).duration == some 5
#guard (amfProvides false true true { duration := some 5 }).duration == none
#guard amfDuration true (some 3) (some 9) == some 3
#guard amfDuration false (some 3) (some 9) == some 9
#guard amfDuration true none (some 9) == some 9
#guard amfStart true (some 3) none 100 == 3
#guard amfStart true none none 100 == 100
#guard amfStart false (some 3) none 100 == 100
#guard amfStart true none (some 7) 100 == 100
#guard amfStart false (some 3) (some 7) 100 == 7
#guard (amfTimers true { t3512 := some 1 } {}).t3512 == some 1
#guard mobileReachable 10 50 60 (some 100) == 111
#guard mobileReachable 500 50 60 (some 100) == 500
#guard mobileReachable 10 50 60 none == 10

-- UE: discontinuous coverage
#guard sendTime 1000 (some 100) 250 == some 952
#guard sendTime 1000 none 250 == none
def dc0 : UeDc := { state := .registered .normalService }
def dc1 := dc0.onReturn (some 100) 250
#guard dc1.state == .registered .attemptingRegistrationUpdate && dc1.timer == some 48
#guard !dc1.maySignal
#guard (dc1.onEvent .paging).maySignal
#guard (dc0.onReturn none 7) == dc0
#guard dc1.onExpiry (some true) == some .mobilityRegistrationUpdate
#guard dc1.onExpiry (some false) == none
#guard returnAction (some false) true true == some .chooseRegisteredSubstate
#guard returnAction none true true == some .mobilityRegistrationUpdate
#guard returnAction none true false == none
#guard returnAction (some true) false true == none

-- UE: activation through registration without start
def a1 := onRegistrationDone {} false s0
#guard a1.ue.tg.state == .registered .noCellAvailable
#guard a1.phase == .active && !a1.asActive
#guard a1.running == ["T3512", "T3346", "slice-deregistration-inactivity"]
#guard a1.ue.registrationAttempts == 0 && a1.ue.serviceRequestAttempts == 0
#guard !(onRegistrationDone { deactivateAs := false } false s0).asActive == false

-- with a start
def a2 := onRegistrationDone {} true s0
#guard a2.ue.tg.state == .registered .normalService && a2.phase == .startPending && a2.asActive
#guard (onStartReached {} a2).ue.tg.state == .registered .noCellAvailable
#guard onStartReached {} s0 == s0

-- local de-registration and de-registration activation
#guard (onLocalDereg {} a1).ue.tg.state == .deregistered .noCellAvailable
#guard onLocalDereg { localDereg := false } a1 == a1
#guard onLocalDereg {} s0 == s0
def d1 := onDeregistrationDone s0
#guard d1.ue.tg.state == .deregistered .noCellAvailable && !d1.asActive
#guard d1.running == ["T3512", "T3346"]

-- end
#guard (comeOut a1).1.asActive && (comeOut a1).2 && (comeOut a1).1.phase == .inactive

end FiveGLean.TS24501.MM.Gen2.Unavail.Tests
