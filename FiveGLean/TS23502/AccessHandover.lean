/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: handover between 3GPP and non-3GPP access (clauses 4.9.2 and 4.9.3)

Moving a PDU Session between accesses is modelled as one function over the
session context; the variants of the clauses differ by direction and by whether
the N3IWF is in the visited or the home PLMN. Trusted non-3GPP access follows the
same procedure with TNAP and TNGF substituted.
-/

namespace FiveGLean.TS23502.AccessHandover

open FiveGLean.Spec

/-- Access types of a PDU Session. -/
inductive Access where
  | threeGpp
  | untrustedNon3gpp
  | trustedNon3gpp
  deriving DecidableEq, Repr

/-- The UE registers over the target access first when not yet registered
there. -/
@[req "REQ-23502-4.9.2.1-001" "REQ-23502-4.9.2.2-001" "REQ-23502-4.9.2.3.1-001"
  "REQ-23502-4.9.2.3.2-001"]
def mustRegister (registered : List Access) (target : Access) : Bool :=
  !registered.contains target

/-- The same rule when the N3IWF is used towards untrusted non-3GPP access. -/
@[req "REQ-23502-4.9.2.4.1-001" "REQ-23502-4.9.2.4.2-001"]
def mustRegisterViaN3iwf (registered : List Access) : Bool :=
  mustRegister registered .untrustedNon3gpp

/-- Over trusted non-3GPP access, the registration via untrusted access is substituted by the
registration via trusted access (clause 4.12a.2.2). -/
@[req "REQ-23502-4.9.3.0-004"]
def mustRegisterViaTnap (registered : List Access) : Bool :=
  mustRegister registered .trustedNon3gpp

/-- A PDU Session context held by AMF and SMF. -/
structure Session where
  id : Nat
  access : Access
  qosFlows : List Nat
  epsBearers : List Nat
  controlPlaneOnly : Bool
  smContextAtAmf : Bool
  policyAssociation : Bool
  deriving DecidableEq, Repr

/-- Result of moving a session. -/
structure Move where
  session : Session
  releaseCommandToUe : Bool
  establishmentFlows : List Nat
  policyDeleted : Bool
  deriving DecidableEq, Repr

/-- Move one session: all QoS flows applicable to the target access are given in
the establishment accept and N2 SM information, no release command is sent to the
UE, step 11 of 4.3.4.2 is not run so the AMF/SMF context stays. -/
@[req "REQ-23502-4.9.2.1-002" "REQ-23502-4.9.2.1-003" "REQ-23502-4.9.2.1-004"
  "REQ-23502-4.9.2.2-002"]
def move (s : Session) (target : Access) (applicable : Nat → Bool) : Move :=
  ⟨{ s with access := target }, false, s.qosFlows.filter applicable, false⟩

/-- A moved session is not released: its SM context and policy association are
kept. -/
theorem move_keeps (s : Session) (t : Access) (p : Nat → Bool) :
    (move s t p).releaseCommandToUe = false ∧
    (move s t p).session.smContextAtAmf = s.smContextAtAmf ∧
    (move s t p).session.policyAssociation = s.policyAssociation := ⟨rfl, rfl, rfl⟩

/-- Also for the N3IWF variants: no release command and no policy deletion. -/
theorem move_noRelease (s : Session) (t : Access) (p : Nat → Bool) :
    (move s t p).releaseCommandToUe = false ∧ (move s t p).policyDeleted = false :=
  ⟨rfl, rfl⟩

/-- A step of the release of the source access (clauses 4.3.4.2, 4.3.4.3 and 4.12.7). -/
inductive ReleaseStep where
  /-- Release of the resources of the source AN. -/
  | anResources
  /-- N4 release of the source user plane. -/
  | n4
  /-- The PDU Session Release Command to the UE. -/
  | commandToUe
  /-- Step 11: the release of the SM context between AMF and SMF. -/
  | releaseSmContext
  /-- `Npcf_SMPolicyControl_Delete`. -/
  | policyDelete
  deriving DecidableEq, Repr

/-- All the steps of an ordinary release. -/
def fullRelease : List ReleaseStep :=
  [.anResources, .n4, .commandToUe, .releaseSmContext, .policyDelete]

/-- The SMF releases the source access of a moved session when its user plane is active there:
the session is not released, so no release command goes to the UE, step 11 is not executed, and
the SM context and the policy association stay. -/
@[req "REQ-23502-4.9.2.2-003" "REQ-23502-4.9.2.2-004" "REQ-23502-4.9.2.3.1-004"
  "REQ-23502-4.9.2.3.1-005"]
def sourceReleaseSteps (userPlaneActive : Bool) : List ReleaseStep :=
  if userPlaneActive then
    fullRelease.filter fun s => s != .commandToUe && s != .releaseSmContext && s != .policyDelete
  else []

/-- The same release when the source or target access is served through another PLMN. -/
@[req "REQ-23502-4.9.2.4.1-003" "REQ-23502-4.9.2.4.1-004" "REQ-23502-4.9.2.3.2-003"
  "REQ-23502-4.9.2.3.2-004"]
def homeRoutedSourceReleaseSteps (userPlaneActive : Bool) : List ReleaseStep :=
  sourceReleaseSteps userPlaneActive

/-- `Nsmf_PDUSession_Update Request` of the H-SMF towards the V-SMF of the source side. -/
structure HsmfReleaseRequest where
  /-- The UE is not to be notified. -/
  ueNotToBeNotified : Bool
  deriving DecidableEq, Repr

/-- The H-SMF says in the update request that the UE shall not be notified. -/
@[req "REQ-23502-4.9.2.4.2-003"]
def hsmfReleaseRequest : HsmfReleaseRequest :=
  { ueNotToBeNotified := true }

/-- The release in the source V-SMF does not delete the policy association at the PCF. -/
@[req "REQ-23502-4.9.2.4.2-005"]
def vplmnSourceReleaseSteps (userPlaneActive : Bool) : List ReleaseStep :=
  sourceReleaseSteps userPlaneActive

/-- In the home routed case the H-SMF marks the update so that the UE is not
notified, the V-SMF sends no release command and the policy is not deleted. -/
@[req "REQ-23502-4.9.2.4.2-004"]
def vsmfSendsRelease (ueNotToBeNotified : Bool) : Bool := !ueNotToBeNotified

/-- Home routed QoS information: the H-SMF returns all flows for the target and
the V-SMF includes those acceptable under VPLMN policy. -/
def roamingFlows (flows : List Nat) (hsmfApplicable vplmnAccepts : Nat → Bool) : List Nat :=
  (flows.filter hsmfApplicable).filter vplmnAccepts

/-- `Nsmf_PDUSession_Update Response` of the H-SMF towards the V-SMF: the QoS
information for the target access and, for EPS interworking, the EPS bearer
contexts and the linked EBI. -/
structure HsmfUpdateResponse where
  qosFlows : List Nat
  epsBearers : List Nat
  linkedEbi : Option Nat
  deriving DecidableEq, Repr

/-- For a session eligible to EPS interworking the update response also contains
the EPS bearer contexts and the linked EBI. -/
@[req "REQ-23502-4.9.2.3.1-002" "REQ-23502-4.9.2.3.1-003" "REQ-23502-4.9.2.4.1-002"]
def hsmfUpdateResponse (eligible : Bool) (s : Session) (applicable : Nat → Bool)
    (linkedEbi : Nat) : HsmfUpdateResponse :=
  { qosFlows := s.qosFlows.filter applicable
    epsBearers := if eligible then s.epsBearers else []
    linkedEbi := if eligible then some linkedEbi else none }

/-- `Nsmf_PDUSession_Create Response` of the H-SMF towards the V-SMF: the QoS information for the
target access. -/
structure HsmfCreateResponse where
  qosFlows : List Nat
  deriving DecidableEq, Repr

/-- The create response of the H-SMF contains all QoS flows of the PDU Session applicable to the
target access, so that the V-SMF can include those acceptable to the VPLMN. -/
@[req "REQ-23502-4.9.2.3.2-002" "REQ-23502-4.9.2.4.2-002"]
def hsmfCreateResponse (s : Session) (applicable : Nat → Bool) : HsmfCreateResponse :=
  { qosFlows := s.qosFlows.filter applicable }

/-- Steps 2 and 3 are repeated for every session to move. -/
@[req "REQ-23502-4.9.2.1-005" "REQ-23502-4.9.2.2-005" "REQ-23502-4.9.2.3.1-006"
  "REQ-23502-4.9.2.3.2-005"]
def moveAll (ss : List Session) (toMove : Session → Bool) (target : Access)
    (applicable : Nat → Bool) : List Session :=
  ss.map fun s => if toMove s then (move s target applicable).session else s

/-- Steps 2 and 3 for every session to be moved from 3GPP access to untrusted non-3GPP
access. -/
@[req "REQ-23502-4.9.2.4.1-005" "REQ-23502-4.9.2.4.2-006"]
def moveAllN3iwf (ss : List Session) (toMove : Session → Bool) (applicable : Nat → Bool) :
    List Session :=
  moveAll ss (fun s => toMove s && s.access == .threeGpp) .untrustedNon3gpp applicable

/-- No session is lost by moving. -/
theorem moveAll_length (ss : List Session) (f : Session → Bool) (t : Access)
    (p : Nat → Bool) : (moveAll ss f t p).length = ss.length := by simp [moveAll]

/-- A session with the Control Plane Only Indication cannot move to non-3GPP
access, where Control Plane CIoT optimisation is not supported. -/
def mayMove (s : Session) (target : Access) : Bool :=
  target == .threeGpp || !s.controlPlaneOnly

/-- Why the AMF rejects a PDU Session establishment request received over non-3GPP access. -/
inductive Non3gppEstablishmentRejection where
  /-- Control Plane CIoT Optimisation is not supported over non-3GPP accesses. -/
  | controlPlaneCiotNotSupported
  deriving DecidableEq, Repr

/-- The AMF rejects the establishment request over non-3GPP access of a PDU Session associated
with the Control Plane Only Indication. -/
@[req "REQ-23502-4.9.2.2-006"]
def amfRejectCpOnlyOverNon3gpp (s : Session) (target : Access) :
    Option Non3gppEstablishmentRejection :=
  if target != .threeGpp && s.controlPlaneOnly then some .controlPlaneCiotNotSupported else none

/-- Why a handover between accesses fails. -/
inductive HoFailure where
  /-- Not allowed by policy. -/
  | policy
  /-- The access network rejected the resource setup. -/
  | anResourceRejected
  deriving DecidableEq, Repr

/-- When a handover between 3GPP and non-3GPP access that the UE triggered fails, the network
keeps the PDU Session: it stays on its source access, with no release command and no policy
deletion. -/
@[req "REQ-23502-4.9.2.0-001"]
def afterFailedHandover (s : Session) (_why : HoFailure) : Move :=
  ⟨s, false, [], false⟩

/-- Handover may be triggered by radio conditions or user interaction. -/
inductive Trigger where
  | radio
  | user
  deriving DecidableEq, Repr

end FiveGLean.TS23502.AccessHandover
