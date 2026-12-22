/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.Interfaces

/-!
# TS 33.501 clause 10: security of IMS emergency sessions

The model decides, from the authentication result and the serving network
policy, which NAS protection an emergency session gets. The main theorem states
that the NULL algorithms are only ever used when the policy allows
unauthenticated emergency sessions.
-/

namespace FiveGLean.TS33501

/-- How an emergency request is served. -/
inductive EmergencyProtection where
  /-- the current or new 5G security context -/
  | normal
  /-- NAS SMC with NEA0 and NIA0 -/
  | nullAlgorithms
  | rejected
  deriving DecidableEq, Repr

/-- What the network knows after trying to authenticate. -/
inductive AuthState where
  | currentContextOnly
  | succeeded
  | failedAtUe
  | failedAtNetwork
  | noVector
  deriving DecidableEq, Repr

/-- The AMF decision for a UE asking for emergency services. -/
@[req "REQ-33501-10.2.2.2-002" "REQ-33501-10.2.2.2-005" "REQ-33501-10.2.2.2-006" "REQ-33501-10.2.2.2-007"]
def amfEmergency (policyAllowsUnauthenticated : Bool) : AuthState → EmergencyProtection
  | .currentContextOnly | .succeeded => .normal
  | _ => if policyAllowsUnauthenticated then .nullAlgorithms else .rejected

@[req "REQ-33501-10.2.1.3-003" "REQ-33501-10.2.1.3-004" "REQ-33501-10.2.1.3-006" "REQ-33501-10.2.1.3-011"]
theorem null_only_if_allowed (p : Bool) (a : AuthState)
    (h : amfEmergency p a = .nullAlgorithms) : p = true := by
  cases p <;> cases a <;> simp [amfEmergency] at h <;> rfl

/-- Without a subscriber identity or vectors, or after a failed verification, the
NULL algorithms are selected whatever the UE announced. -/
@[req "REQ-33501-10.2.2.2-011" "REQ-33501-10.2.2.2-012" "REQ-33501-10.2.2.2-003" "REQ-33501-10.2.2.1-001"]
def emergencyNasAlgs (d : EmergencyProtection) (announced : Nat × Nat) : Option (Nat × Nat) :=
  match d with
  | .normal => some announced
  | .nullAlgorithms => some (0, 0)
  | .rejected => none

theorem null_ignores_announced (a b : Nat × Nat) :
    emergencyNasAlgs .nullAlgorithms a = emergencyNasAlgs .nullAlgorithms b := rfl

/-- A normal registration comes first for a deregistered UE; authentication
failure is then handled as in any registration, and the emergency bearers are
protected like normal ones. -/
@[req "REQ-33501-10.2.1.2-001" "REQ-33501-10.2.1.2-002" "REQ-33501-10.2.1.2-003" "REQ-33501-10.2.1.2-004"]
def deregisteredEmergency (authenticated : Bool) : EmergencyProtection :=
  if authenticated then .normal else .rejected

/-- With a current context the UE protects NAS, RRC and UP traffic with it, the
AMF may accept the PDU session and may re-authenticate; a later integrity or
ciphering failure is treated as usual. -/
@[req "REQ-33501-10.2.1.3-001" "REQ-33501-10.2.1.3-002" "REQ-33501-10.2.1.2-005" "REQ-33501-10.2.1.1-001"]
def registeredEmergency (requestValidated : Bool) : Option EmergencyProtection :=
  if requestValidated then some .normal else none

/-- The UE keeps the current context after authentication, whether it succeeds or
fails (reporting the failure in the latter case). -/
structure UeEmergencyAuth where
  keepsCurrent : Bool
  sendsFailure : Bool
  deriving DecidableEq, Repr

@[req "REQ-33501-10.2.1.3-007" "REQ-33501-10.2.1.3-008" "REQ-33501-10.2.1.3-009" "REQ-33501-10.2.1.3-012"]
def ueOnEmergencyAuth (verified : Bool) : UeEmergencyAuth := ⟨true, !verified⟩

/-- The UE accepts NULL algorithms only for an emergency session it intends or
has in progress. -/
@[req "REQ-33501-10.2.1.3-010" "REQ-33501-10.2.2.2-004" "REQ-33501-10.2.2.2-008" "REQ-33501-10.2.2.2-009"]
def ueAcceptsNullSmc (emergencyOngoingOrIntended : Bool) : Bool := emergencyOngoingOrIntended

/-- Accepting a NULL SMC during emergency registration makes any authentication
unsuccessful: the new K_AUSF is dropped, and the stored native context is marked
invalid and left untouched. -/
structure AfterNullSmc where
  keepNewKausf : Bool
  storedNativeValid : Bool
  writeCurrentToStorage : Bool
  deriving DecidableEq, Repr

@[req "REQ-33501-10.2.2.2-010" "REQ-33501-10.2.2.1-003" "REQ-33501-10.2.2.1-004" "REQ-33501-10.2.2.2-001"]
def afterNullSmc : AfterNullSmc := ⟨false, false, false⟩

/-- With NIA0 the NAS connection survives a COUNT wrap without a new K_AMF. -/
@[req "REQ-33501-10.2.2.1-005"]
def keepNasOnWrap (nia0 newKamf : Bool) : Bool := nia0 || newKamf

/-- Handover: a UE without a valid 5G subscription is unauthenticated; NIA0 is
used when the target policy allows it, and the session stays unauthenticated
towards another RAT. -/
@[req "REQ-33501-10.2.2.1-002" "REQ-33501-10.2.2.1-006" "REQ-33501-10.2.2.1-007" "REQ-33501-10.2.2.1-008"]
def emergencyAfterHandover (validSubscription policyAllows : Bool) : EmergencyProtection :=
  if validSubscription then .normal
  else if policyAllows then .nullAlgorithms else .rejected

/-- The failure message together with the emergency request, or with the EC
Indication, lets the AMF continue; the SMF is told the call is unauthenticated. -/
@[req "REQ-33501-10.2.2.2-013" "REQ-33501-10.2.2.2-014"]
def unauthenticatedIndication (emergencyRequest authFailure policyAllows : Bool) : Bool :=
  emergencyRequest && authFailure && policyAllows

/-- Redirection to E-UTRAN for emergency services is protected by the AS context,
which the AMF sets up with Initial Context Setup. -/
@[req "REQ-33501-10.2.1.1-002" "REQ-33501-10.2.1.1-003" "REQ-33501-10.2.1.3-005"]
def mayRedirectToEutran (asContextSetUp : Bool) : Bool := asContextSetUp

end FiveGLean.TS33501
