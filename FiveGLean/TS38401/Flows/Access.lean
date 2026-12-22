/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38401.Flows.Common

/-!
# Access, RRC state transitions, reestablishment and TNL associations
(TS 38.401 clauses 8.1, 8.6, 8.7, 8.8, 8.9.1, 8.9.6, 8.10, 11.1)
-/

namespace FiveGLean.TS38401

/-! ## UE initial access (8.1) -/

def initialAccessRrcSetup : Flow :=
  [rrc .ue .du "RRCSetupRequest",
   f1 .du .cu "InitialULRRCMessageTransfer",
   f1 .cu .du "DLRRCMessageTransfer", rrc .du .ue "RRCSetup",
   rrc .ue .du "RRCSetupComplete", f1 .du .cu "ULRRCMessageTransfer",
   ng .cu .amf "InitialUEMessage",
   ng .amf .cu "InitialContextSetupRequest"]

/-- UE context setup in the DU, which may carry the SecurityModeCommand. -/
@[req "REQ-38401-8.1-001"]
def initialAccessContext : Flow :=
  [f1 .cu .du "UEContextSetupRequest",
   rrc .du .ue "SecurityModeCommand",
   f1 .du .cu "UEContextSetupResponse",
   rrc .ue .du "SecurityModeComplete", f1 .du .cu "ULRRCMessageTransfer"]

def initialAccessReconfiguration : Flow :=
  dlRrc .cu .du "RRCReconfiguration" ++ ulRrc .du .cu "RRCReconfigurationComplete" ++
  [ng .cu .amf "InitialContextSetupResponse"]

def initialAccess : Flow :=
  initialAccessRrcSetup ++ initialAccessContext ++ initialAccessReconfiguration

/-- The AMF is answered only after the UE completed the reconfiguration. -/
theorem initialAccess_response_last {t : List Msg} (h : accepts initialAccess t = true)
    (hr : (ng .cu .amf "InitialContextSetupResponse").msg ∈ t) :
    [(rrc .ue .du "RRCReconfigurationComplete").msg,
      (ng .cu .amf "InitialContextSetupResponse").msg].Sublist t :=
  before_of_precedes (f := initialAccess) (by decide) h hr

/-! ## Initial access with E1 and F1 (8.9.1) -/

/-- The bearer context is set up after the AMF request and before the F1 UE
context setup; the DL address allocated by the DU is then given to the CU-UP. -/
def initialAccessE1 : Flow :=
  initialAccessRrcSetup ++ bearerSetup .cucp .cuup ++ initialAccessContext.take 3 ++
  bearerMod .cucp .cuup ++ initialAccessContext.drop 3 ++ initialAccessReconfiguration

theorem initialAccessE1_dlAddress_after_du {t : List Msg} (h : accepts initialAccessE1 t = true)
    (hm : (e1 .cucp .cuup "BearerContextModificationRequest").msg ∈ t) :
    [(f1 .du .cu "UEContextSetupResponse").msg,
      (e1 .cucp .cuup "BearerContextModificationRequest").msg].Sublist t :=
  before_of_precedes (f := initialAccessE1) (by decide) h hm

/-! ## RRC state transitions (8.6, 8.9.6) -/

def connectedToInactive : Flow :=
  [act .cu "decide RRC_INACTIVE",
   f1 .cu .du "UEContextReleaseCommand", rrc .du .ue "RRCRelease",
   f1 .du .cu "UEContextReleaseComplete"]

/-- Resume: the gNB-CU allocates the F1AP ID and sets up the context, except for
transitions due to signalling exchange only. -/
@[req "REQ-38401-8.6.2-001"]
def inactiveToActive : Flow :=
  optional [up .cn .cu "DL data", f1 .cu .du "Paging", radio .du .ue "Paging"] ++
  [rrc .ue .du "RRCResumeRequest", f1 .du .cu "InitialULRRCMessageTransfer"] ++
  optional (ctxSetup .cu .du) ++
  dlRrc .cu .du "RRCResume" ++ ulRrc .du .cu "RRCResumeComplete"

/-- The inactivity monitoring result makes the CU-CP decide that the UE goes to
RRC inactive. -/
@[req "REQ-38401-8.9.6.1-001"]
def inactiveDecision : Flow :=
  [(e1 .cuup .cucp "BearerContextInactivityNotification").o,
   act .cucp "decide RRC_INACTIVE"]

/-- RRC connected to inactive with CU-CP and CU-UP: the CU-UP keeps the bearer
context, the E1 connection and the tunnels. -/
@[req "REQ-38401-8.9.6.1-002"]
def connectedToInactiveE1 : Flow :=
  bearerSetup .cucp .cuup ++ inactiveDecision ++ bearerMod .cucp .cuup ++
  [f1 .cucp .du "UEContextReleaseCommand", rrc .du .ue "RRCRelease",
   f1 .du .cucp "UEContextReleaseComplete"]

/-- What the gNB-CU-UP keeps for an RRC inactive UE. -/
structure InactiveCuUp where
  bearerContext : Bool := true
  e1Connection : Bool := true
  ngUTeids : List Nat
  f1UlTeids : List Nat
  deriving DecidableEq, Repr

def inactiveToConnectedE1 : Flow :=
  [up .cn .cuup "DL data", e1 .cuup .cucp "DLDataNotification",
   f1 .cucp .du "Paging", radio .du .ue "Paging",
   rrc .ue .du "RRCResumeRequest", f1 .du .cucp "InitialULRRCMessageTransfer"] ++
  ctxSetup .cucp .du ++ dlRrc .cucp .du "RRCResume" ++ ulRrc .du .cucp "RRCResumeComplete" ++
  bearerMod .cucp .cuup

theorem inactiveToConnectedE1_resume_after_context {t : List Msg}
    (h : accepts inactiveToConnectedE1 t = true)
    (hm : (rrc .du .ue "RRCResume").msg ∈ t) :
    [(f1 .du .cucp "UEContextSetupResponse").msg, (rrc .du .ue "RRCResume").msg].Sublist t :=
  before_of_precedes (f := inactiveToConnectedE1) (by decide) h hm

/-! ## RRC connection reestablishment (8.7) -/

/-- F1AP IDs carried in the DL RRC MESSAGE TRANSFER of a reestablishment. -/
@[req "REQ-38401-8.7-001"]
def reestablishmentOldDuId (lastServingDu thisDu : Nat) (oldId : Nat) : Option Nat :=
  if lastServingDu = thisDu then some oldId else none

/-- Either node may then modify the UE context. -/
@[req "REQ-38401-8.7-002" "REQ-38401-8.7-003"]
def reestablishmentModification : Flow :=
  optional (ctxMod .cu .du) ++
  optional [f1 .du .cu "UEContextModificationRequired",
    f1 .cu .du "UEContextModificationConfirm"]

def reestablishment : Flow :=
  [radio .ue .du "preamble", radio .du .ue "RandomAccessResponse",
   rrc .ue .du "RRCReestablishmentRequest", f1 .du .cu "InitialULRRCMessageTransfer"] ++
  dlRrc .cu .du "RRCReestablishment" ++ ulRrc .du .cu "RRCReestablishmentComplete" ++
  reestablishmentModification ++ dlRrc .cu .du "RRCReconfiguration" ++
  ulRrc .du .cu "RRCReconfigurationComplete"

/-! ## TNL associations (8.8, 8.10, 11.1) -/

/-- An interface instance with its TNL associations and the UE bindings
(UE, TNLA). -/
structure Tnlas where
  associations : List Nat
  bindings : List (Nat × Nat) := []
  deriving DecidableEq, Repr

namespace Tnlas

/-- The peer adds an association. On F1-C the gNB-CU may ask for it and the
gNB-DU may add one towards an endpoint already in use; likewise on E1 and Xn-C. -/
@[req "REQ-38401-8.8-001" "REQ-38401-8.8-002"]
def add (t : Tnlas) (a : Nat) : Tnlas := { t with associations := a :: t.associations }

@[req "REQ-38401-8.10-001" "REQ-38401-8.10-002"]
abbrev addE1 := add

@[req "REQ-38401-11.1-001" "REQ-38401-11.1-002"]
abbrev addXn := add

/-- A UE message arriving on another association moves the UE binding there. -/
@[req "REQ-38401-8.8-004" "REQ-38401-8.10-004" "REQ-38401-11.1-003"]
def receiveUe (t : Tnlas) (ue a : Nat) : Tnlas :=
  { t with bindings := (ue, a) :: t.bindings.filter (·.1 != ue) }

theorem receiveUe_binds (t : Tnlas) (ue a : Nat) :
    (t.receiveUe ue a).bindings.lookup ue = some a := by
  simp [receiveUe]

end Tnlas

/-- On an additional association of a set-up interface, the first message is the
configuration update carrying the sending node's ID. -/
@[req "REQ-38401-8.8-003"]
def f1FirstMessageOk (msgs : List String) : Bool :=
  msgs.head?.all (· == "GNBDUConfigurationUpdate")

@[req "REQ-38401-8.10-003"]
def e1FirstMessageOk (msgs : List String) : Bool :=
  msgs.head?.all (· == "GNB-CU-UP-ConfigurationUpdate")

#guard f1FirstMessageOk ["GNBDUConfigurationUpdate", "ULRRCMessageTransfer"]
#guard !f1FirstMessageOk ["ULRRCMessageTransfer"]

end FiveGLean.TS38401
