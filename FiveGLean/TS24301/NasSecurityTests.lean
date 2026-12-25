/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.NasProtection
import FiveGLean.TS24301.SecurityContext

/-! # Tests for TS 24.301 clause 4.4 -/

namespace FiveGLean.TS24301.SecCtx

private def nat : Context := ⟨.native, some 1, true, false⟩
private def map : Context := ⟨.mapped, some 2, true, false⟩

#guard (deleteKsi nat).ksi = none
#guard (takeAtHandover ⟨some nat, none, some nat⟩ map).nonCurrent = some nat
#guard (takeAtHandover ⟨some map, none, some nat⟩ map).partialNative = some nat
#guard (onDeregistered ⟨some map, some nat, some nat⟩).current = some nat
#guard (onDeregistered ⟨some map, some nat, some nat⟩).partialNative = none
#guard (onStorageEvent {} ⟨some nat, true⟩ .attachInitiated).valid = false
#guard (onStorageEvent ⟨some nat, none, none⟩ ⟨none, false⟩ (.transition .other .deregistered))
  = ⟨some nat, true⟩
#guard (ueEmergencyHandover true 1 2 ⟨0, 0, 4, 0, .mapped⟩).key = .local
#guard (ueEmergencyHandover false 1 2 ⟨0, 0, 4, 0, .mapped⟩).key = .derived 1 2 4
#guard mmeEmergencyHandover false false 1 = none
#guard initialProtection ⟨some nat, none, none⟩ (.controlPlaneServiceRequest true) =
  some .partiallyCiphered
#guard tauWithoutContext false true = some .none
#guard (reestablishmentChoices true ⟨some nat, none, none⟩).contains .securityModeControl
#guard (mapByModeControl ⟨none, none, none⟩ ⟨none, none, none⟩ true 1).isSome
#guard mapByModeControl ⟨some nat, none, none⟩ ⟨none, none, none⟩ true 1 = none
#guard newContextExchange ⟨none, none, none⟩ = none
#guard (modifiedContextExchange ⟨some nat, none, none⟩ .selectNewAlgorithms).map (·.context) =
  some nat
#guard mmeVerifies [(1, 7)] (fun k m => k + m.length) 1 [0, 0] 9
#guard !mmeVerifies [(1, 7)] (fun k m => k + m.length) 1 [0, 0] 8
#guard !mmeVerifies [(1, 7)] (fun k m => k + m.length) 2 [0, 0] 9
#guard attachOtherwise true (some ⟨0, 0, 1⟩) (some 2) = none
#guard (attachOtherwise false none none).isSome
#guard (attachFromN1 true (some ⟨3, 4, 1⟩) [] (0, 0)).any (·.mapped.counts = ⟨3, 4⟩)
#guard !ueReestablished .serviceRequest .radioBearersSetUp
#guard (srvccSucceeded ⟨none, ⟨some nat, none, none⟩⟩ (mmeSrvcc ⟨1, 2, 3⟩)).store.nonCurrent
  = some nat
#guard (srvccFailed true ⟨⟨some map, none, none⟩, some (mmeSrvcc ⟨1, 2, 2⟩)⟩).store.current = none
#guard (srvccFailed false ⟨⟨some map, none, none⟩, some (mmeSrvcc ⟨1, 2, 2⟩)⟩).store.current
  = some map

end FiveGLean.TS24301.SecCtx

namespace FiveGLean.TS24301.NasProt

#guard (Count.input ⟨1, 2⟩) = 258
#guard increment ⟨0, 255⟩ = ⟨1, 0⟩
#guard estimate 8 510 1 = 513
#guard estimateShort 40 9 = 41
#guard afterSending 4 true true = 4
#guard (accept ⟨some 5⟩ 5 true).isNone
#guard accept ⟨some 5⟩ 7 true = some ⟨some 7⟩
#guard accept ⟨none⟩ 0 true = some ⟨some 0⟩
#guard mmeOnNasToken ⟨3, 0⟩ [] 0 [] = ⟨3, 0⟩
#guard (mmeOnNasToken ⟨3, 0⟩ [] 4 (TS33401.ueMakeToken [] 5).1).uplink = 5
#guard (ueSends ⟨3, 0⟩).2.uplink = 4
#guard (mmeSends ⟨0, 7⟩).1 = 7
#guard mappedCounters .handoverFromUtranGeran = ⟨0, 0⟩
#guard (receiverInputs 510 (.full 1)).integrity = 513
#guard (onCloseToWrap 10 ⟨12, 0⟩ false false).action = .newAuthentication
#guard (onCloseToWrap 10 ⟨12, 0⟩ false false).ueCountsOnActivation = some ⟨0, 0⟩
#guard (onCloseToWrap 10 ⟨12, 0⟩ false false).mmeCountsOnActivation = some ⟨0, 0⟩
#guard (onCloseToWrap 10 ⟨12, 0⟩ true false).action = .continueContext
#guard nextInContext true ⟨65535, 255⟩ = some ⟨0, 0⟩
#guard nextInContext false ⟨65535, 255⟩ = none
#guard (onSendNearWrap .ue false true false (some 1)).eksi = none
#guard (onSendNearWrap .mme false true false (some 1)).eksi = some 1
#guard (onSendNearWrap .ue true true false (some 1)) = ⟨false, some 1⟩
#guard (onSendNearWrap .ue false true true (some 1)).releaseSignalling = false
#guard ueProcesses false false (.identityRequest true)
#guard ueProcesses true false (.identityRequest true) = false
#guard mmeProcesses false false false .serviceRequest = false
#guard commandHash (fun r => r.take 2) [1, 2, 3] true .securityModeControl = some [1, 2]
#guard commandHash (fun r => r.take 2) [1, 2, 3] true .authenticate = none
#guard mmeProcesses false true false .serviceRequest
#guard bearersAfterServiceRequest true false [.ordinary, .emergency, .rlos] = [.emergency, .rlos]
#guard bearersAfterServiceRequest false true [.ordinary, .rlos] = [.ordinary, .rlos]
#guard (onFailedServiceMessage (E := Nat) ⟨some 1, none⟩ true).map (fun r => (r.1, r.2.emm)) =
  some (9, some 1)
#guard initialCiphering .attachRequest = .none
#guard mmeDiscardsInitial (.emmTransport true) .none
#guard cipheredMessage (fun l => l.map (· + 1)) true [0, 1, 2, 3, 4, 5, 6, 7] =
  [0, 1, 2, 3, 4, 5, 7, 8]
#guard cipheredMessage (fun l => l.map (· + 1)) false [0, 1, 2, 3, 4, 5, 6, 7] =
  [0, 1, 2, 3, 4, 5, 6, 7]
#guard ueCiphers .notSecure (.controlPlaneServiceRequest true)
#guard ueCiphers .secure .other
#guard ueCiphers .secure .tauRequest = false
#guard ueCiphers .releasedOrMovedToOtherRat .other = false
#guard partiallyCiphered (fun l => l.map (· + 1)) (.controlPlaneServiceRequest true) [1] [2] [3] =
  some [1, 3, 3]
#guard cipheredTransport id (.emmTransport false) [1] = none

end FiveGLean.TS24301.NasProt
