/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23502.Nsac
import FiveGLean.TS23502.SecondaryAuth
import FiveGLean.TS23502.N4Procedures
import FiveGLean.TS23502.SubscriberData
import FiveGLean.TS23502.OtherServices

/-!
# Tests for TS 23.502 clauses 4.2.11, 4.3, 4.4 and 4.5
-/

open FiveGLean.TS23502

#guard Nsac.shares 10 3 == [4, 3, 3]
#guard (Nsac.eacStep 1 100 90 101 ⟨false⟩).2 == some ⟨1, true⟩
#guard (Nsac.eacStep 1 100 90 89 ⟨true⟩).2 == some ⟨1, false⟩
#guard Nsac.sessionFlag .maLegReleased == .decrease

#guard [SecondaryAuth.AaaAnswer.challenge, .challenge, .failure].foldl
  SecondaryAuth.authStep (.exchanging 0) == .rejected

#guard N4.driftDomains none [1, 2] == [1, 2]
#guard N4.driftDomains (some 2) [1, 2] == [2]
#guard N4.firstDownlinkReport ⟨false, none, false, false, false, true⟩ false true 5 46 ==
  some (.firstDownlinkNoTunnel 5 (some 46))
#guard (N4.release (N4.setup true [] .upf "upf1" []).1 .smf "upf1").isEmpty
#guard (N4.setup false [] .upf "upf1" []).2 == false
#guard (N4.setup false [] .smf "upf1" []).2

#guard SubscriberData.serviceGap true false 11 10 == .byConfigurationUpdate
#guard SubscriberData.udmAfterPurge true false == [.unsubscribe]

/- A full slice refuses a new UE, but not one that is already counted. -/
#guard (OtherServices.ueAdmission ⟨[⟨7, [.threeGpp], []⟩]⟩ 1 8 .threeGpp).1 == .maximumReached
#guard (OtherServices.ueAdmission ⟨[⟨7, [.threeGpp], []⟩]⟩ 1 7 .non3Gpp).1 == .notReached
#guard (OtherServices.sessionAdmission [(7, 1)] 1 (7, 1) [.non3Gpp]).2 == [(7, 1)]
#guard (OtherServices.sessionAdmission [(7, 1)] 1 (7, 2) [.threeGpp]).1.1 == .maximumReached

#guard N4.establishmentSliceInfo true "internet" 1 == some ("internet", 1)
#guard N4.measurementReport [] == none
#guard N4.trafficDetectionReport ⟨true, none, false, false, false, false⟩ (.startOfTraffic 3) ==
  some ⟨.upf, .smf, .startOfTraffic 3⟩
#guard N4.trafficDetectionReport ⟨true, none, false, false, false, false⟩ (.stopOfTraffic 3) ==
  some ⟨.upf, .smf, .stopOfTraffic 3⟩
#guard N4.trafficDetectionReport ⟨false, none, false, false, false, false⟩ (.startOfTraffic 3) ==
  none
#guard (N4.n6TrafficReport [5] ⟨6, (0, 1), 20, none⟩).isNone
#guard (N4.associateIfFteid [] "upf1" [] false).isNone
#guard (N4.onSetupRequest .upf [] "smf1" [1] [2]).2 == ⟨.upf, [2]⟩
#guard (N4.reportPathFailure [(1, "a"), (2, "b")] "b").affectedSessions == [2]
#guard N4.rulesModifiedOnPause [⟨1, 1, true⟩, ⟨1, 2, false⟩] == [⟨1, 1, false⟩]
#guard N4.onSmfMessage ⟨true, false⟩ .other == ⟨true, false⟩
#guard SubscriberData.serviceGapDelivery true false 11 5 20 10 == .pending
#guard SubscriberData.serviceGapDelivery true false 30 5 20 10 == .byConfigurationUpdate

#guard SecondaryAuth.onDnAaaSuccess ⟨none, none, true, some 4⟩ ==
  [.subscribeDnAaaNotification, .assignAddress 4]
#guard (SecondaryAuth.vlanHandling .ip true [1]).isNone
#guard SecondaryAuth.dnAaaChange ⟨true, 1⟩ .revoke == ⟨false, 1⟩
#guard SecondaryAuth.onAaaEvent .revoke true == .release
#guard SecondaryAuth.onAaaEvent (.update 2) false == .none
#guard SecondaryAuth.onReauthFailure true == (.release, true)
#guard SecondaryAuth.onReauthFailure false == (.none, false)
#guard SecondaryAuth.onUeUnreachable false == .requestRelease
#guard SecondaryAuth.l2tpRequired ["corp"] "corp"
#guard (SecondaryAuth.pcoAuthentication true none none).isNone
