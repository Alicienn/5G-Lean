/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23502.Nsac
import FiveGLean.TS23502.SecondaryAuth
import FiveGLean.TS23502.N4Procedures
import FiveGLean.TS23502.SubscriberData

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
#guard (N4.release (N4.setup [] .upf "upf1" []).1 .smf "upf1").isEmpty

#guard SubscriberData.serviceGap true false 11 10 == .byConfigurationUpdate
#guard SubscriberData.udmAfterPurge true false == [.unsubscribe]
