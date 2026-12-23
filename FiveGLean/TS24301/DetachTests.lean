/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.Detach

/-! Executable checks for the EPS detach procedure. -/
namespace FiveGLean.TS24301.Detach

#guard switchOffIndicated .usimRemoval
#guard selectIdentity false true == .imsi
#guard (afterRequestSent .registeredNormalService .epsDetach false) ==
  (.deregisteredInitiated, .other, true)
#guard (afterRequestSent .registeredNormalService .imsiDetach true).2.2 == false
#guard switchOffPeriod true false == 85 && switchOffPeriod false true == 14 &&
  switchOffPeriod false false == 5
#guard abortEnd { detachType := .imsiDetach } == (.registeredNormalService, .null)
#guard abortEnd { detachType := .epsDetach, disablingEps := true } == (.null, .other)
#guard (T3421.expire ⟨4⟩).2 == .abort
#guard taChange true == .abortLocalDetach
#guard taChange false == .abortAndReinitAfterTau
#guard txFailureWithTaiChange false true == .restartProcedure
#guard mmeStateAfterDetach .reattachNotRequired (some 2) .registeredNormalService ==
  .registeredNormalService
#guard mmeStateAfterDetach .reattachRequired none .registeredNormalService == .deregistered
#guard causeForNotAllowedLocation { detachType := .reattachNotRequired, satelliteOrLspNotAllowedLocation := true } ==
  some 78
#guard disasterCause true true true false == some (11, true) &&
  disasterCause true true false true == some (13, true) && disasterCause false true true true == none
#guard causeActions {} 3 |>.contains (.enterState .deregisteredNoImsi)
#guard causeActions {} 99 == []
#guard attachCollision .reattachRequired none == .abortDetachDeleteBearersProgressAttach
#guard tauCollision .imsiDetach none == .abortDetachStopT3422ProgressTau
#guard serviceCollisionCsFallback .imsiDetach none false == .ignoreAndProgressDetach
#guard serviceCollisionCsFallback .imsiDetach none true == .progressBoth
#guard onT3421Expiry 3 { detachType := .epsDetach } == none
#guard causeActions { singleRegistration := true } 8 |>.contains .set5gmmDeregistered5U3
#guard causeActions { imsiAttachedNonEps := true } 12 |>.contains .handleMmPer24008

end FiveGLean.TS24301.Detach
