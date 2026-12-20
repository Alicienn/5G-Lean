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
#guard taChange true false == .abortLocalDetach
#guard taChange false false == .abortAndReinitAfterTau
#guard mmeStateUnchanged .reattachNotRequired (some 2)
#guard !mmeStateUnchanged .reattachRequired none
#guard mandatoryCause { detachType := .reattachNotRequired, satelliteOrLspNotAllowedLocation := true } ==
  some 78
#guard causeActions {} 3 |>.contains (.enterState .deregisteredNoImsi)
#guard causeActions {} 99 == []
#guard attachCollision .reattachRequired none == .abortDetachDeleteBearersProgressAttach
#guard tauCollision .imsiDetach none == .abortDetachStopT3422ProgressTau
#guard serviceCollision .imsiDetach none true false == .ignoreAndProgressDetach
#guard storeForbiddenTais (fun x => x < 10) [1, 20, 5] == [1, 5]

end FiveGLean.TS24301.Detach
