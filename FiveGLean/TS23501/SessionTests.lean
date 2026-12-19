/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Session

/-!
# TS 23.501: tests of the session models (SSC modes, PDU types, always-on)
-/

namespace FiveGLean.TS23501.Tests

open FiveGLean.TS23501

def sub : SscSubscription := { allowed := [.m1, .m2], default := .m1 }

def req0 : SscRequest := { ueMode := none, pduType := .ipv4, staticIp := false, sub := sub, localMode := none }

#guard selectSscMode req0 == .accepted .m1
#guard selectSscMode { req0 with ueMode := some .m2 } == .accepted .m2
#guard selectSscMode { req0 with ueMode := some .m3 } == .rejected [.m1, .m2]
#guard selectSscMode { req0 with ueMode := some .m2, staticIp := true } == .accepted .m1
#guard selectSscMode { req0 with pduType := .ethernet, sub := { allowed := [.m3], default := .m3 } } == .rejected []
#guard sscApplies .m3 .ethernet .threeGpp == false
#guard sscApplies .m1 .unstructured .nonThreeGpp
#guard permittedAction .m2 .ipv4 false .releaseSession
#guard !permittedAction .m2 .ipv4 true .releaseSession
#guard permittedAction .m3 .ipv6 false .newAnchorSameSession
#guard !permittedAction .m3 .ipv4 false .newAnchorSameSession
#guard reattemptMode [.m3, .m2] [.m1, .m2] == some .m2

#guard alwaysOnDecision { ueRequested := true, smfPolicyOk := true, homeRouted := true, vsmfOk := false } == false
#guard alwaysOnDecision { ueRequested := true, smfPolicyOk := true, homeRouted := false, vsmfOk := false }
#guard mustReactivate true true true
#guard ueRequestsUpActivation true false .pagingResponse
#guard !ueRequestsUpActivation false false .signallingOnly

def pol : UpfVlanPolicy := { insertTag := some 100, allowed := [5], discardNoAllowed := true }

#guard upfUplink pol { tags := [5] } == some { tags := [100, 5] }
#guard upfUplink pol { tags := [6] } == none
#guard upfDownlink pol { tags := [100, 5] } == { tags := [5] }
#guard vlanSwitchOk { tags := [5] } { tags := [5, 7] }
#guard !vlanSwitchOk { tags := [5] } { tags := [6] }
#guard (({} : MacTable).learn 1 7).sessionsOf 1 == [7]
#guard (PtpMap.lookup [(10, 1), (11, 2)] 11) == some 2
#guard unstructuredLimit 64 == 128
#guard pcoDnsSecurity true false "x" == none
#guard N6Config.shared.psaNeedsMac

end FiveGLean.TS23501.Tests
