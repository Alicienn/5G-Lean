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

-- A successful prior result can be skipped when local policy permits.
#guard maySkipSecondAccess .success true
#guard !(maySkipSecondAccess .failure true)

-- A session marked control-plane-only cannot use N3.
#guard !(sessionMayUseN3 ⟨true, true⟩ ⟨3, true⟩)

-- NB-IoT caps the number of active user-plane sessions at two.
#guard validActivationCount .nbIot 2
#guard !(validActivationCount .nbIot 3)
#guard amfMayActivate .nbIot 2

-- Either connection-management state can run the N3 establishment procedure.
#guard procedureMayStart .idle
#guard procedureMayStart .connected

-- Re-binding toward N3IWF and explicit re-bind mechanisms install the new TNLA.
#guard rebindTowardAnNode [(1, 4)] ⟨1, 7⟩ .n3iwf == [(1, 7)]
#guard (rebindWithMechanism [(1, 4)] ⟨1, 9⟩ .triangularRedirection).2 == .redirectOnResponse 9
#guard (rebindWithMechanism [(1, 4)] ⟨1, 9⟩ .amfInitiatedMessage).2 == .sendOnNewTnla 9
#guard (rebindWithMechanism [(1, 4)] ⟨1, 9⟩ .bindingReleaseUpdate).2 == .releaseAndRebind 9

-- SMF-triggered N3 establishment fails when NB-IoT already has two active sessions.
#guard smfN3EstablishDecision .nbIot 2 == .rejectN1N2Failure
#guard smfN3EstablishDecision .nbIot 1 == .proceed
#guard smfN3EstablishDecision .other 5 == .proceed


