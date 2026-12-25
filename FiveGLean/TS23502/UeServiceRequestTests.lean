/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23502.UeServiceRequest
import FiveGLean.TS23502.ProcedureChoices

/-! Executable checks for the UE triggered Service Request. -/
namespace FiveGLean.TS23502

open FiveGLean.TS23501

/-- Test AN parameters. -/
def tAn : AnParams := { tmsi := 1, plmn := 1, cause := .moData, tais := [10, 11] }
/-- Test message. -/
def tMsg : SrMsg := { trigger := .userData, an := tAn, toActivate := [1, 2], allowed := [] }
/-- Test session with pending data. -/
def tS1 : PduSession := { id := 1, access := .threeGpp, pendingData := true }
/-- Test always-on session. -/
def tS2 : PduSession := { id := 2, access := .threeGpp, alwaysOn := true }
/-- Test UE. -/
def tUe : UeCtx := { cm := .idle, sessions := [tS1, tS2, { id := 3, access := .nonThreeGpp }] }
/-- Test AMF. -/
def tAmf : AmfCtx := { cm := .idle, sessions := [tS1, tS2] }

#guard ueMayInitiate { cm := .idle, serviceGapRunning := true } false == false
#guard ueMayInitiate { cm := .connected, serviceGapRunning := true } false == true
#guard ueMayInitiate tUe true == false
#guard (ueSelect tUe .userData .threeGpp).map (·.id) == [1, 2]
#guard (ueSelect { tUe with inNonAllowedArea := true } .psDataOffReport .threeGpp) == []
#guard (ueBuildMsg tUe .userData .threeGpp tAn true true).nasContainer
#guard amfDecide tAmf tMsg == none
#guard amfDecide tAmf { tMsg with integrityProtected := false } == some .integrityFailure
#guard (serviceRequest tUe tAmf tMsg).ueCm == .connected
#guard (serviceRequest tUe tAmf tMsg).activated.map (·.id) == [1, 2]
#guard (serviceRequest tUe { tAmf with refused := [2] } tMsg).activated.map (·.id) == [1]
#guard (serviceRequest tUe { tAmf with nbIot := true, maxUp := 1 } tMsg).activated.length == 1
#guard (serviceRequest tUe { tAmf with serviceGapRemaining := 5 } tMsg).backoff == some 5
#guard (serviceRequest tUe { tAmf with serviceGapRemaining := 5 } tMsg).ueCm == .idle
#guard (serviceRequest tUe tAmf { tMsg with rejectPaging := true }).activated == []
#guard n2Messages .separate [1, 2, 3] == [[1], [2], [3]]
#guard n2Messages .single [1, 2, 3] == [[1, 2, 3]]
#guard multiUsimRejectPaging { tUe with cm := .idle, multiUsim := true } true true true (some 3) ==
  some ⟨true, false, some 3⟩
#guard multiUsimRejectPaging { tUe with cm := .idle, multiUsim := true } true true false
  (some 3) == none
#guard multiUsimRejectPaging { tUe with cm := .idle } true true true none == none
#guard ueReleaseRequest { tUe with cm := .connected, multiUsim := true } .threeGpp true true
  (some 2) == some ⟨false, true, some 2⟩
#guard ueDeleteRestrictionRequest { tUe with cm := .idle, multiUsim := true } .threeGpp true true ==
  some ⟨false, true, none⟩
#guard n2SingleRequest true 1 [1, 2] == none
#guard smfSmResponse none (some 1) == some ⟨none, some 1⟩
#guard smfSmResponse none none == none
#guard smfRanFeature .congestionMonitoring false true true == .congestionMonitoring
#guard smfRanFeature .ecnL4sAtUpf false true true == .ecnL4sAtUpf
#guard smfRanFeature .none true true true == .none
#guard smfRanFeature .ecnL4sInRan false true true == .none
#guard informMoException true true .moExceptionData [4] == [(4, true)]
#guard informMoException true false .moExceptionData [4] == []
#guard forwardN2 [(1, 7), (2, 8)] [(2, 20), (1, 10), (3, 30)] == [⟨8, 2, 20⟩, ⟨7, 1, 10⟩]
#guard timeZoneIe (some 1) (some 1) == none
example : acceptCmUe .connectedInactive = .connected := by decide

-- PS Data Off status change in a Non-Allowed Area sets the exemption flag.
#guard ueExemptFlag { tUe with inNonAllowedArea := true } .psDataOffReport == true
#guard (ueBuildMsg { tUe with inNonAllowedArea := true } .psDataOffReport .threeGpp tAn true true).exempt == true
#guard ueExemptFlag tUe .psDataOffReport == false

/-! The Service Gap and the Non-Allowed Area do not stop the answer to a paging. -/

#guard amfDecide { tAmf with serviceGapRemaining := 5, awaitingMtResponse := true } tMsg == none
#guard amfDecide { tAmf with nonAllowedArea := true, awaitingMtResponse := true } tMsg == none
#guard amfDecide { tAmf with nonAllowedArea := true } tMsg == some .nonAllowedArea
#guard activateSet { tAmf with nonAllowedArea := true } tMsg true == []

/-! A rejected or absent Paging Restriction Information removes the stored one. -/

#guard updateRestriction { tAmf with pagingRestriction := some 1, acceptRestriction := false }
  { tMsg with releaseRequest := true, pagingRestriction := some 2 } == none
#guard updateRestriction { tAmf with pagingRestriction := some 1 }
  { tMsg with rejectPaging := true } == none

-- Steering follows what the AMF concludes from the Network Behaviour, and needs EPC.
#guard steeringPermittedWeighed { cm := .idle, steer := true, epcAvailable := true }
  (fun _ _ epc => epc) none {}
#guard !steeringPermittedWeighed { cm := .idle, steer := true, epcAvailable := false }
  (fun _ _ _ => true) none {}

end FiveGLean.TS23502
