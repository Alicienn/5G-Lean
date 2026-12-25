/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import Lean
import FiveGLean.TS23502.N2Misc

/-!
# Tests for TS 23.502 N2 miscellaneous procedures

Executable checks for binding changes, slice result handling, and N3 transfer
eligibility and limits.
-/

open FiveGLean.TS23502

-- Updating one UE's binding preserves a unique selected association.
#guard bindUE [(1, 4), (2, 5)] 1 9 == [(2, 5), (1, 9)]

-- Releasing one UE's binding preserves the other UE's association.
#guard releaseBinding [(1, 4), (2, 5)] 1 == [(2, 5)]

-- A requested rebind installs the new TNLA for its UE.
#guard rebind [(1, 4), (2, 5)] ⟨2, 8⟩ == [(1, 4), (2, 8)]
#guard (handleAmfFailure [(1, 4), (2, 5)] 1 ⟨true, true⟩).1 == [(2, 5)]
#guard (handleAmfFailure [(1, 4), (2, 5)] 1 ⟨true, true⟩).2 == ⟨true, true⟩

-- A newly received EAP result replaces the previous result for its slice.
#guard storeSliceResult [(7, .failure), (8, .success)] 7 .success ==
  [(8, .success), (7, .success)]

-- Revocation removes the slice's stored authentication result.
#guard revokeSlice [(7, .success), (8, .failure)] 7 == [(8, .failure)]

-- On a second access the stored result and the policy decide.
#guard secondAccessNssaaSkipped [(7, .success)] 7 (· == .success)
#guard secondAccessNssaaSkipped [(7, .failure)] 7 (fun _ => true)
#guard !(secondAccessNssaaSkipped [(7, .success)] 8 (fun _ => true))
#guard nssaaMayTrigger true false true
#guard !(nssaaMayTrigger false true true)
#guard nssaaDeregistration [] false [(7, 62)] == some [(7, 62)]
#guard nssaaDeregistration [] true [(7, 62)] == none
#guard amfForgetSliceStatus true [8] [(7, .success)] 7 == []
#guard amfForgetSliceStatus true [7] [(7, .success)] 7 == [(7, .success)]
#guard revokedAllowedNssai [] [(1, true), (2, false)] [1, 2] == some [2]
#guard (ucuAfterRevocation [2] true).registrationRequested
#guard amfAllowedNssaiAfterRevocation [] [(2, false)] [] true == some [2]
#guard amfAllowedNssaiAfterRevocation [] [(2, false)] [] false == none
#guard (amfUcuAfterRevocation [2] true true).registrationRequested
#guard !(amfUcuAfterRevocation [2] true false).registrationRequested
#guard !(amfUcuAfterRevocation [2] false true).registrationRequested
#guard (amfUeTnlaChoice [] 1 4 none).1 == [(1, 4)]
#guard (amfUeTnlaChoice [] 1 4 (some 5)).2 == some (.redirectOnResponse 5)
#guard (amfReleaseBindingKeepingUe [(1, 4)] 1 ⟨true, true⟩).1 == []
#guard dataBearer true true == .userPlane
#guard capMatchRequest true (some 3) == some ⟨some 3⟩
#guard amfMaySendCapMatchRequest true false (some 3) == none
#guard amfMaySendCapMatchRequest false true (some 3) == none
#guard amfMaySendCapMatchRequest true true none == some ⟨none⟩

-- A session marked control-plane-only cannot use N3.
#guard !(sessionMayUseN3 ⟨true, true⟩ ⟨3, true⟩)

-- NB-IoT caps the number of active user-plane sessions at two.
#guard ueSessionsToActivate .nbIot 1 [5, 6, 7] == [5]
#guard ueSessionsToActivate .other 1 [5, 6, 7] == [5, 6, 7]
#guard validActivationCount .nbIot 2
#guard !(validActivationCount .nbIot 3)
#guard amfMayActivate .nbIot 2

-- Re-binding toward N3IWF and explicit re-bind mechanisms install the new TNLA.
#guard amfRebindTowardAnNode [⟨1, .ngRan, 4⟩, ⟨1, .n3iwf, 4⟩] 1 .n3iwf true (some 7) ==
  [⟨1, .ngRan, 4⟩, ⟨1, .n3iwf, 7⟩]
#guard amfRebindTowardAnNode [⟨1, .n3iwf, 4⟩] 1 .n3iwf true none == [⟨1, .n3iwf, 4⟩]
#guard amfRebindTowardAnNode [⟨1, .n3iwf, 4⟩] 1 .n3iwf false (some 7) == [⟨1, .n3iwf, 4⟩]
#guard amfTriangularRedirection true false 9 == some (.redirectOnResponse 9)
#guard amfTriangularRedirection false true 9 == some (.sendOnNewTnla 9)
#guard amfTriangularRedirection false false 9 == none
#guard (rebindWithMechanism [(1, 4)] ⟨1, 9⟩ .triangularRedirection).2 == .redirectOnResponse 9
#guard (rebindWithMechanism [(1, 4)] ⟨1, 9⟩ .amfInitiatedMessage).2 == .sendOnNewTnla 9
#guard (rebindWithMechanism [(1, 4)] ⟨1, 9⟩ .bindingReleaseUpdate).2 == .releaseAndRebind 9

-- SMF-triggered N3 establishment fails when NB-IoT already has two active sessions.
#guard smfN3EstablishDecision .nbIot 2 == .rejectN1N2Failure
#guard smfN3EstablishDecision .nbIot 1 == .proceed
#guard smfN3EstablishDecision .other 5 == .proceed


