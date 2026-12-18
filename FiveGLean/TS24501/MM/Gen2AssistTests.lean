/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.Gen2AssistProofs

/-!
# Executable runs of the paging assistance information
-/

namespace FiveGLean.TS24501.MM.Gen2.Assist.Tests

open FiveGLean.TS24501.MM.Gen2.Assist

def u0 : UeAssist := {}
def ur : UeAssist := ueOnRegistration .wus .initial false false (some [1, 2]) u0

#guard ur.usable && ur.info == some [1, 2]
#guard !(ueOnRegistration .wus .mobility false false none ur).usable
#guard (ueOnRegistration .wus .mobility false false none ur).info == none
-- PEIPS: a periodic registration leaves the state unchanged
#guard ueOnRegistration .peips .periodic false false none ur == ur
#guard !(ueOnRegistration .peips .mobility false false none ur).usable
#guard (ueOnRegistration .lpWusps .initial false false (some [3]) u0).usable
#guard indicateToLower (ueOnRegistration .peips .initial false false (some [4]) u0) == some [4]
#guard indicateToLower u0 == none

-- emergency PDU session
def ue1 := ur.onEvent .wus .established
#guard !ue1.usable
#guard (ue1.onEvent .wus .released).usable
#guard (ue1.onEvent .wus .locallyReleasedAndInfoReceived).usable
#guard (ue1.onEvent .wus .handoverNon3gpp).usable
#guard !(ue1.onEvent .wus .transferToEps).usable
#guard (ue1.onEvent .peips .transferToEps).usable
#guard u0.onEvent .wus .established == u0

-- missed IE because of emergency PDU session, release triggers a registration
def um := ueOnRegistration .wus .mobility true true none ur
#guard um.missedDueToEmergency
#guard !(ueOnRegistration .wus .mobility true false none ur).missedDueToEmergency
#guard !(ueOnRegistration .wus .mobility false true none ur).missedDueToEmergency
#guard needsReRegistration true um true
#guard !needsReRegistration true um false
#guard !needsReRegistration false um true
#guard !needsReRegistration true ur true

-- UE paging probability
#guard mayIncludeProbability true true {}
#guard !mayIncludeProbability true false {}
#guard !mayIncludeProbability false true {}
#guard !mayIncludeProbability true true { initialForEmergencyPdu := true }
#guard !mayIncludeProbability true true { updateForEmergencyPduAttempting := true }
#guard !mayIncludeProbability true true { updateWithEmergencyPdu := true }
#guard mayNegotiate false && !mayNegotiate true

-- network
def n1 := netOnRegistration .wus .initial true true (some [9]) {}
#guard n1.supportIndication && n1.info == some [9] && n1.usable
#guard (netOnRegistration .wus .mobility true false none n1).info == none
#guard (netOnRegistration .peips .periodic true false none n1) == n1
#guard !(n1.onEvent .wus .established).usable
#guard ((n1.onEvent .wus .established).onEvent .wus .released).usable

-- LP-WUS options need LP-WUS
#guard ({ disabling := true } : LpWusSupport).valid == false
#guard ({ lpWus := true, disabling := true, lpWuspsAssist := true } : LpWusSupport).valid

end FiveGLean.TS24501.MM.Gen2.Assist.Tests
