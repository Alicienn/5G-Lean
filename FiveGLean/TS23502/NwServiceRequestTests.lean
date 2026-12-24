/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23502.NwServiceRequest

/-! Executable checks for the network triggered Service Request model. -/
namespace FiveGLean.TS23502

open FiveGLean.TS23501

private def ctx : AmfUeContext :=
  { rm := ⟨.registered, .deregistered⟩, cm := ⟨.idle, .idle⟩ }

private def req3 : N1N2Request := { pduAccess := .threeGpp }

#guard amfHandleN1N2 ctx req3 == ⟨.attemptingToReach, .page .threeGpp, false⟩
#guard amfHandleN1N2 { ctx with mico := true } req3 == ⟨.ueNotReachable false, .none, false⟩
#guard amfHandleN1N2 { ctx with mico := true, asyncComm := true } req3 ==
  ⟨.asyncInvoked, .none, false⟩
#guard amfHandleN1N2 { ctx with cm := ⟨.connected, .idle⟩ } req3 == ⟨.transferred, .deliver, false⟩
#guard (amfHandleN1N2 { ctx with nonAllowedArea := true } req3).response ==
  .reachableOnlyRegulatory
#guard amfHandleN1N2 { ctx with nonAllowedArea := true }
  { req3 with regulatoryPriority := true } == ⟨.attemptingToReach, .page .threeGpp, false⟩
#guard ueOnPaging ⟨.idle, .idle⟩ false true false .nonThreeGpp == .serviceRequest .threeGpp true
#guard amfNasNotification
  { ctx with rm := ⟨.registered, .registered⟩, cm := ⟨.idle, .connected⟩,
             preferNotifyViaOther := true } req3 == some (.nonThreeGpp, .threeGpp, true)
#guard amfBlocksPaging (some 1) (· == 1)
#guard !amfBlocksPaging (some 2) (· == 1)
#guard !amfBlocksPaging none (fun _ => true)
#guard ueAllowedOnPaging ⟨.idle, .idle⟩ [(1, 5), (2, 6)] (fun _ => true) [5] [] (fun _ => true)
  == some [1]
#guard amfHandleN1N2 { ctx with regWithAmfChange := true } req3 ==
  ⟨.temporarilyRejected, .none, false⟩
#guard amfHandleN1N2 { ctx with pagingBlocked := true, smfSubscribedReachability := false } req3 ==
  ⟨.pagingBlocked, .none, false⟩
#guard amfHandleN1N2
  { ctx with rm := ⟨.registered, .registered⟩, cm := ⟨.idle, .connected⟩,
             preferNotifyViaOther := true } req3 == ⟨.attemptingToReach, .nasNotify .nonThreeGpp, true⟩
#guard amfHandleN1N2
  { ctx with rm := ⟨.registered, .registered⟩ } { pduAccess := .nonThreeGpp } ==
  ⟨.attemptingToReach, .page .threeGpp, false⟩

#guard (upfDownlink {} 1 46 .ipv4 true).2 == some ⟨1, some 46⟩
#guard (upfDownlink {} 1 46 .ethernet true).2 == some ⟨1, none⟩
#guard (upfDownlink (upfDownlink {} 1 0 .ipv4 false).1 1 0 .ipv4 false).2 == none
#guard (upfDownlink {} 1 0 .ipv4 false).1.notifiedFlows == [1]

#guard smfGuardStep .ready .tempRejected == (.guardRunning, some .startGuardTimer)
#guard smfGuardStep .guardRunning (.amfMessage 7) == (.ready, some (.reinvoke 7))
#guard (planExtendedBuffering 30 10 (some 5) 3 false).bufferingTime == 30
#guard sessionsToActivate [⟨1, false⟩, ⟨2, true⟩] [] == [2]
#guard followUpAfterService true == [.ueConfigUpdateNewGuti]
#guard ueOnIndication ⟨.idle, .connected⟩ false false true true (.nasNotification .nonThreeGpp .threeGpp)
  == .serviceRequest .threeGpp false

example (c : AmfUeContext) (r : N1N2Request) (x : Access) (h : c.mico = true) :
    (amfHandleN1N2 c r).action ≠ .page x := mico_not_paged c r x h

-- Split SMF and UE helper checks.
#guard smfUnreachableUpfAction (.ueNotReachable false) false .stopNotificationsAndDiscard == true
#guard smfUnreachableUpfAction (.ueNotReachable false) true .discardBufferedDl == false
#guard smfMayRefrainFromN1N2 (.ueNotReachable false) false == true
#guard ueOnPaging ⟨.idle, .idle⟩ false false true .threeGpp == .serviceRequest .threeGpp false
#guard ueOnNasNotification ⟨.idle, .connected⟩ true .nonThreeGpp .threeGpp ==
  .serviceRequest .threeGpp false

end FiveGLean.TS23502
