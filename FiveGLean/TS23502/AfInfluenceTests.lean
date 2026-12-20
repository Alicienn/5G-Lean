/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23502.AfInfluence

/-! Executable checks for AF influence, UP deactivation, and slice selection. -/

namespace FiveGLean.TS23502

private def afSample : AfInfluenceRequest :=
  { transaction := 7, ueAddress := some 11, privateAddress := true,
    hrSbo := true, supi := some 4, hplmnContext := some (1, 2),
    dnais := [9, 10], sfcIds := [3], headerControl := some 5,
    eventSubscriptions := [6], considerN6Delay := true,
    notificationTarget := some 8 }

#guard afIsHrSbo {} afSample
#guard (afStoreRequest {} afSample).1.udrRequests == [afSample]
#guard (afStoreRequest {} afSample).2
#guard (afPolicyFromRequest afSample).dnais == [9, 10]
#guard (afPolicyFromRequest afSample).sfcIds == [3]
#guard (afPolicyFromRequest afSample).headerControl == some 5
#guard (afPolicyFromRequest afSample).measureN6Delay
#guard (afPcfPolicyUpdate .viaNef afSample).notificationTarget == some 8
#guard (afPcfPolicyUpdate .viaNef afSample).receivedViaNef
#guard !(afPcfPolicyUpdate .directPcf afSample).receivedViaNef

private def relocationState : AfRelocationState :=
  { requestRouting := some 4, activeDnai := some 1, afAcknowledged := true }

private def relocationGoodReply : AfRelocationReply :=
  { accepted := true, targetDnai := some 2, routingData := some 4, uplinkBuffering := false }

private def relocationBadReply : AfRelocationReply :=
  { accepted := true, targetDnai := some 2, routingData := some 5 }

#guard (afRelocationReply relocationState relocationGoodReply true).activeDnai == some 2
#guard (afRelocationReply relocationState relocationBadReply false).activeDnai == some 1
#guard (afHrSboHandle true true).provideHomeContext
#guard (afHrSboHandle true true).notifyAmf

#guard (afDeactivateUp { alwaysOn := true } .inactivity true false).reportInactivity == false
#guard (afDeactivateUp { alwaysOn := false } .inactivity true false).reportInactivity
#guard (afDeactivateUp { upfAtN3 := true } .areaExit true false).releaseN3Upf
#guard (afDeactivateUp { rrcInactive := true } .ladnExit false true).ranSignalsNow == false
#guard (afSelectSliceInstance [3, 4] true).selectedInstance == some 3
#guard (afSelectSliceInstance [] true).changedSlices

example (s : AfDeactivateState) (c : AfDeactivateCause) (r l : Bool)
    (h : s.alwaysOn = true) :
    (afDeactivateUp s c r l).reportInactivity = false := by
  exact af_always_on_no_inactivity_report s c r l h

end FiveGLean.TS23502
