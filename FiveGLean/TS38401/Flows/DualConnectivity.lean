/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38401.Flows.Common

/-!
# Multi-connectivity, bearer contexts over F1-U and network sharing
(TS 38.401 clauses 8.4, 8.9.2, 8.9.3, 8.11, 8.16)
-/

namespace FiveGLean.TS38401

/-! ## SN addition and release (8.4.1, 8.4.2) -/

/-- What the gNB-DU needs to decide between delta and full configuration. -/
structure SetupForSn where
  sourceCellGroupConfig : Bool
  secondaryNodeChange : Bool
  duDecidesFull : Bool
  deriving DecidableEq, Repr

/-- The request may carry the source cell group configuration. The DU performs,
and reports, full configuration without it, in a Secondary Node change, or when
it decides so. -/
@[req "REQ-38401-8.4.1.1-001" "REQ-38401-8.4.1.1-002"]
def fullConfiguration (s : SetupForSn) : Bool :=
  !s.sourceCellGroupConfig || s.secondaryNodeChange || s.duDecidesFull

def sgnbAddition : Flow := [x2 .mn .cu "SgNBAdditionRequest"] ++ ctxSetup .cu .du

/-- In the SN initiated release the DU may be stopped before step 1 of TS
37.340. -/
@[req "REQ-38401-8.4.2.1-001"]
def snInitiatedRelease : Flow :=
  ctxMod .cu .du ++ [(x2 .cu .mn "SgNBReleaseRequired").o,
    x2 .mn .cu "UEContextRelease"] ++ ctxRelease .cu .du

def mnInitiatedRelease : Flow :=
  [x2 .mn .cu "SgNBReleaseRequest"] ++ ctxMod .cu .du ++ [x2 .mn .cu "UEContextRelease"] ++
  ctxRelease .cu .du

/-- SCG suspend before RRC_INACTIVE and resume before RRC_CONNECTED (8.4.3): the
DU keeps the lower layer configuration in between. -/
def scgSuspendResume : Flow := ctxMod .cu .du ++ ctxMod .cu .du

/-! ## SCG activation and deactivation (8.4.4) -/

def mnNotify : Flow := optional (bearerMod .cucp .cuup)

/-- SN addition with an SCG activation state. -/
@[req "REQ-38401-8.4.4.1-001" "REQ-38401-8.4.4.1-003" "REQ-38401-8.4.4.1-005"]
def scgAddition : Flow :=
  [xn .mn .cucp "SNodeAdditionRequest"] ++ optional (bearerSetup .cucp .cuup) ++
  ctxSetup .cucp .du ++ optional (bearerMod .cucp .cuup) ++
  [xn .cucp .mn "SNodeAdditionRequestAcknowledge"] ++ mnNotify

/-- When activation is requested, the SCG status answered is "activated". -/
@[req "REQ-38401-8.4.4.1-002" "REQ-38401-8.4.4.1-004"]
def scgStatusAnswer (activationRequested duActivates : Bool) : Bool :=
  activationRequested || duActivates

theorem scgStatusAnswer_requested (d : Bool) : scgStatusAnswer true d = true := rfl

@[req "REQ-38401-8.4.4.2-001" "REQ-38401-8.4.4.2-002" "REQ-38401-8.4.4.2-003"]
def scgMnModification : Flow :=
  [xn .mn .cucp "SNodeModificationRequest"] ++ optional (bearerMod .cucp .cuup) ++
  [f1 .cucp .du "UEContextModificationRequest",
   (f1 .du .cucp "UEContextModificationResponse").o] ++ bearerMod .cucp .cuup ++
  [xn .cucp .mn "SNodeModificationRequestAcknowledge"] ++ mnNotify

@[req "REQ-38401-8.4.4.3-001" "REQ-38401-8.4.4.3-002" "REQ-38401-8.4.4.3-003"]
def scgSnModification : Flow :=
  optional (bearerMod .cucp .cuup) ++ ctxMod .cucp .du ++ optional (bearerMod .cucp .cuup) ++
  [xn .cucp .mn "SNodeModificationRequired"] ++ mnNotify ++
  [xn .mn .cucp "SNodeModificationConfirm"]

/-! ## Bearer context over F1-U (8.9.2, 8.9.3) -/

def bearerContextSetupOverF1U : Flow :=
  [act .cucp "trigger bearer context setup"] ++ bearerSetup .cucp .cuup ++ ctxSetup .cucp .du ++
  bearerMod .cucp .cuup

/-- Release initiated by the gNB-CU-CP, which may receive the X2 UE Context
Release of the MeNB in between. -/
@[req "REQ-38401-8.9.3.1-001"]
def bearerReleaseByCp : Flow :=
  bearerMod .cucp .cuup ++ ctxMod .cucp .du ++ [(x2 .mn .cucp "UEContextRelease").o] ++
  bearerRelease .cucp .cuup ++ ctxRelease .cucp .du

/-- Release requested by the gNB-CU-UP. The request may contain the PDCP status;
when it is preserved both modifications are performed. -/
@[req "REQ-38401-8.9.3.2-001" "REQ-38401-8.9.3.2-002" "REQ-38401-8.9.3.2-003"]
def bearerReleaseByUp : Flow :=
  [e1 .cuup .cucp "BearerContextReleaseRequest"] ++
  optional (bearerMod .cucp .cuup ++ ctxMod .cucp .du) ++ [(x2 .mn .cucp "UEContextRelease").o] ++
  bearerRelease .cucp .cuup ++ optional (ctxRelease .cucp .du)

/-! ## Network sharing with multiple cell-ID broadcast (8.11, Annex B) -/

/-- What the DU puts in the initial UL message towards the second operator's
CU: only RRC messages received from the UE and never sent to that CU before. -/
@[req "REQ-38401-8.11.2-001"]
def redirectedContainer {μ : Type} [DecidableEq μ] (received alreadySent : List μ) : List μ :=
  received.filter (!alreadySent.contains ·)

theorem redirectedContainer_fresh {μ : Type} [DecidableEq μ] (r s : List μ) :
    ∀ m ∈ redirectedContainer r s, m ∈ r ∧ m ∉ s := by
  intro m hm
  simpa [redirectedContainer] using hm

/-- Reestablishment when the first CU cannot retrieve the context: it may answer
with PLMN assistance information, and the DU may then redirect the UE. -/
@[req "REQ-38401-8.11.3-001" "REQ-38401-8.11.3-002"]
def sharingRedirect (assistance : Option Nat) (redirect : Bool) : Option Nat :=
  if redirect then assistance else none

/-- DUs sharing radio resources may share the F1-C signalling transport; each
interface instance then owns a range of Transaction IDs, so that the instance of
a message is determined. -/
structure SharedF1C where
  /-- Per instance: (instance, first Transaction ID, number of IDs). -/
  ranges : List (Nat × Nat × Nat)
  deriving DecidableEq, Repr

@[req "REQ-38401-B-001"]
def instanceOf (s : SharedF1C) (transactionId : Nat) : Option Nat :=
  (s.ranges.find? fun r => r.2.1 ≤ transactionId && transactionId < r.2.1 + r.2.2).map (·.1)

/-- Node related signalling may carry information for several logical nodes in
one procedure instance. -/
@[req "REQ-38401-B-002"]
structure NodeRelatedMessage where
  transactionId : Nat
  destinations : List Nat

/-! ## Conditional PSCell addition and change (8.16) -/

def conditionalPsCellAddition : Flow :=
  bearerContextSetupOverF1U ++
  [radio .ue .tDu "random access", up .tDu .tCuup "DL Data Delivery Status",
   f1 .tDu .tCucp "AccessSuccess"]

end FiveGLean.TS38401
