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
@[req "REQ-23502-4.9.2.2-003" "REQ-23502-4.9.2.2-004" "REQ-23502-4.9.2.3.1-004"
  "REQ-23502-4.9.2.3.1-005"]
theorem move_keeps (s : Session) (t : Access) (p : Nat → Bool) :
    (move s t p).releaseCommandToUe = false ∧
    (move s t p).session.smContextAtAmf = s.smContextAtAmf ∧
    (move s t p).session.policyAssociation = s.policyAssociation := ⟨rfl, rfl, rfl⟩

/-- Also for the N3IWF variants: no release command and no policy deletion. -/
@[req "REQ-23502-4.9.2.4.1-003" "REQ-23502-4.9.2.4.1-004" "REQ-23502-4.9.2.3.2-003"
  "REQ-23502-4.9.2.3.2-004"]
theorem move_noRelease (s : Session) (t : Access) (p : Nat → Bool) :
    (move s t p).releaseCommandToUe = false ∧ (move s t p).policyDeleted = false :=
  ⟨rfl, rfl⟩

/-- In the home routed case the H-SMF marks the update so that the UE is not
notified, the V-SMF sends no release command and the policy is not deleted. -/
@[req "REQ-23502-4.9.2.4.2-003" "REQ-23502-4.9.2.4.2-004" "REQ-23502-4.9.2.4.2-005"]
def vsmfSendsRelease (ueNotToBeNotified : Bool) : Bool := !ueNotToBeNotified

/-- Home routed QoS information: the H-SMF returns all flows for the target and
the V-SMF includes those acceptable under VPLMN policy. -/
@[req "REQ-23502-4.9.2.3.1-002" "REQ-23502-4.9.2.3.2-002" "REQ-23502-4.9.2.4.1-002"
  "REQ-23502-4.9.2.4.2-002"]
def roamingFlows (flows : List Nat) (hsmfApplicable vplmnAccepts : Nat → Bool) : List Nat :=
  (flows.filter hsmfApplicable).filter vplmnAccepts

/-- With EPS interworking the update response also carries the EPS bearer
contexts and the linked EBI. -/
@[req "REQ-23502-4.9.2.3.1-003"]
def epsInfo (eligible : Bool) (s : Session) : Option (List Nat) :=
  if eligible then some s.epsBearers else none

/-- Steps 2 and 3 are repeated for every session to move. -/
@[req "REQ-23502-4.9.2.1-005" "REQ-23502-4.9.2.2-005" "REQ-23502-4.9.2.3.1-006"
  "REQ-23502-4.9.2.3.2-005"]
def moveAll (ss : List Session) (toMove : Session → Bool) (target : Access)
    (applicable : Nat → Bool) : List Session :=
  ss.map fun s => if toMove s then (move s target applicable).session else s

/-- Repetition for the N3IWF variants. -/
@[req "REQ-23502-4.9.2.4.1-005" "REQ-23502-4.9.2.4.2-006"]
def moveAllN3iwf (ss : List Session) (applicable : Nat → Bool) : List Session :=
  moveAll ss (fun s => s.access == .threeGpp) .untrustedNon3gpp applicable

/-- No session is lost by moving. -/
theorem moveAll_length (ss : List Session) (f : Session → Bool) (t : Access)
    (p : Nat → Bool) : (moveAll ss f t p).length = ss.length := by simp [moveAll]

/-- A session with the Control Plane Only Indication cannot move to non-3GPP
access, where Control Plane CIoT optimisation is not supported. -/
@[req "REQ-23502-4.9.2.2-006"]
def mayMove (s : Session) (target : Access) : Bool :=
  target == .threeGpp || !s.controlPlaneOnly

/-- A procedure that fails, for example on policy or AN resource rejection, does
not release the PDU Session. -/
@[req "REQ-23502-4.9.2.0-001"]
def onFailure (s : Session) : Session := s

/-- Handover may be triggered by radio conditions or user interaction. -/
inductive Trigger where
  | radio
  | user
  deriving DecidableEq, Repr

/-- Trusted non-3GPP access follows clause 4.9.2 with the substitutions of TNAP
for the untrusted access, TNGF for N3IWF, clause 4.12a.2.2 for registration and
clause 4.12a.5 for session activation. -/
@[req "REQ-23502-4.9.3.0-001" "REQ-23502-4.9.3.0-002" "REQ-23502-4.9.3.0-003"
  "REQ-23502-4.9.3.0-004"]
def substitute : Access → String × String × String
  | .trustedNon3gpp => ("TNAP", "TNGF", "4.12a.2.2")
  | .untrustedNon3gpp => ("untrusted access", "N3IWF", "4.12.2")
  | .threeGpp => ("NG-RAN", "AMF", "4.2.2.2.2")

/-- Activation over trusted access uses clause 4.12a.5. -/
@[req "REQ-23502-4.9.3.0-005"]
def activationClause (a : Access) : String :=
  if a == .trustedNon3gpp then "4.12a.5" else "4.3.2"

end FiveGLean.TS23502.AccessHandover
