/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.AreaLists
import FiveGLean.TS24301.PeriodicTimers
import FiveGLean.TS24301.PowerSaving
import FiveGLean.TS24301.CiotFeatures

/-! Executable checks of the clause 5.3 models. -/

namespace FiveGLean.TS24301

#guard (Areas.onCause ⟨[], []⟩ 12 ⟨1, 2⟩).regional.length = 1
#guard (Areas.onReceivedTais true ⟨[], []⟩ [1] [⟨1, 2⟩, ⟨9, 2⟩] []).roaming = [⟨1, 2⟩]
#guard Areas.onReceivedTais false ⟨[], []⟩ [1] [⟨1, 2⟩] [] = ⟨[], []⟩
#guard Areas.removeReceived ⟨[⟨1, 2⟩], [⟨1, 3⟩]⟩ false [⟨1, 2⟩] = ⟨[], [⟨1, 3⟩]⟩
#guard Areas.removeReceived ⟨[⟨1, 2⟩], []⟩ true [⟨1, 2⟩] = ⟨[⟨1, 2⟩], []⟩
#guard Areas.s101Add true 0 [7] 11 8 = [8]
#guard Areas.s101Add false 0 [7] 11 8 = [7]
#guard Areas.s101List true none = some []
#guard Areas.s101List false (some [7]) = none
#guard Areas.onPlmnEvent [1] .switchOff = [1]
#guard (Periodic.onT3412 false true false .noCell).startT3423
#guard !(Periodic.onT3412 false false true .noCell).startT3423
#guard (Periodic.onT3412 false false false .normalService).periodicTauDue
#guard Periodic.storeT3412 true 60 { t3312 := some 30 } = { t3412 := some 60, t3312 := some 30 }
#guard Periodic.storeT3412 false 60 { t3312 := some 30 } = { t3412 := some 60 }
#guard Periodic.t3346InReject .attachReject true true 60 = some 60
#guard Periodic.t3346InReject .attachReject true false 60 = none
#guard Periodic.t3346InReject .attachReject false true 60 = none
#guard (Periodic.onT3412 true true false .noCell).localDetach
#guard (Periodic.onNormalService (Periodic.onT3423Expiry { t3423Running := true })).initiateTau
#guard Periodic.t3402After (.fromReject 9) (.attachReject (.seconds 3) false) = .fromReject 9
#guard Periodic.t3402After (.fromReject 9) .newPlmnSelected = .default
#guard Periodic.t3346AtSwitchOn ⟨some 100, true⟩ ⟨true, some 30, true⟩ = some ⟨70, true⟩
#guard Periodic.t3346AtSwitchOn ⟨some 100, true⟩ ⟨true, some 100, true⟩ = none
#guard Periodic.shouldNotReject { procedure := .detachRequest }
#guard Periodic.mayReject true [] { procedure := .detachRequest } = false
#guard Periodic.mayReject false ["ims"] { procedure := .attach, subscribedApns := ["ims"] }
#guard Saving.mayRequestPsm { procedure := .attach, rlos := true } = false
#guard Saving.mayRequestPsm { procedure := .tau }
#guard Saving.mayIncludeWus true { procedure := .tau }
#guard !Saving.mayIncludeWus true { procedure := .tau, hasEmergencyPdn := true }
#guard Saving.mayActivate ⟨some (.seconds 0), false, false, true, true, false⟩ false
#guard !Saving.mayActivate ⟨some .deactivated, false, false, true, true, false⟩ true
#guard (Saving.activatePsm ⟨some (.seconds 0), false, false, true, true, false⟩ false true).isSome
#guard Saving.activatePsm ⟨some (.seconds 0), false, false, true, true, false⟩ false false = none
#guard Saving.extendedDrxIe { procedure := .tau } true 5 = some 5
#guard Saving.extendedDrxIe { procedure := .tau, attachedForEmergency := true } true 5 = none
#guard Saving.extendedDrxIe { procedure := .attach } false 5 = none
#guard Ciot.mayUse (some ⟨true, true, false, true, false, false, false, false, false⟩)
  ⟨true, false, true⟩ = ⟨true, false, false⟩
#guard Ciot.passToLower .nbS1 false false false true = ⟨false, false, true⟩
#guard Ciot.passToLower .wbS1 false false false true = ⟨false, false, false⟩
#guard Saving.negotiatedEdrx { procedure := .tau, hasEmergencyPdn := true } true 5 true 7 = some 7
#guard Saving.negotiatedEdrx { procedure := .tau } true 5 false 7 = none
#guard !Saving.usesEdrx (Saving.onDrxEvent ⟨true, true, false⟩ .emergencyPdnLocallyReleased)
#guard !Saving.usesWus (Saving.onWusEvent { negotiated := true } .emergencyPdnEstablished)
#guard Ciot.netStarts true true 600 true true ⟨false, false, false⟩ = some 360
#guard (Ciot.store [] 1 2 3).length = 1
#guard Ciot.lookup (Ciot.store [] 1 2 3) 4 2 = none
#guard (Ciot.request true false true .attach).racsBit = false
#guard (Ciot.request true true true .attach).available
#guard Ciot.onNewConfiguration true false true true = none
#guard Ciot.inSecurityModeComplete true true true (some 7) = some 7
#guard Ciot.inSecurityModeComplete true false true (some 7) = none
#guard Ciot.onAssigned true false [] 1 2 (some 3) = []
#guard Ciot.onAssigned true true [] 1 2 (some 3) = [(1, 2, 3)]
#guard (Ciot.onDeletion true false true .tauAccept [(1, 2, 3)] 1 false).2 = none
#guard !Ciot.netDeletionIndication true false true .attachAccept
#guard Ciot.netRetrieval true false .attach ⟨true, true, false, false⟩ false = .nothing
#guard Ciot.assign true true true none .attachAccept = none
#guard Ciot.assign true true true (some 5) .attachAccept = some 5

end FiveGLean.TS24301
