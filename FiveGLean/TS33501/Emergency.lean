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

/-! ## Executable registration decision and its security properties

The block below turns the clause 10 rules into total functions: the AMF decision for a
registration request under one of the three network policies of clauses 10.2.2.1 and
10.2.2.2, the UE rule for accepting a NAS SMC with NULL algorithms, the storage rules
after such an SMC, and the UP security policy given to the gNB. The theorems prove that
the NULL algorithms can only appear for an emergency registration, under a policy that
allows unauthenticated sessions, after a failed or impossible authentication, and that a
normal registration or an authenticated emergency UE is never downgraded. -/

/-- The configured network policy (clauses 10.2.2.1 and 10.2.2.2): emergency registrations
rejected, IMSI required with optional authentication, or all UEs allowed. -/
inductive EmergencyPolicy where
  | rejectsEmergency
  | imsiRequiredAuthOptional
  | allUesAllowed
  deriving DecidableEq, Repr

/-- Whether the policy lets an unauthenticated emergency session be set up at all. -/
def EmergencyPolicy.allowsUnauthenticated : EmergencyPolicy → Bool
  | .rejectsEmergency => false
  | .imsiRequiredAuthOptional => true
  | .allUesAllowed => true

/-- Registration type announced by the UE. -/
inductive RegistrationKind where
  | normal
  | emergency
  deriving DecidableEq, Repr

/-- The AMF decision for a registration request. For an emergency registration under a
policy that serves emergencies: an authenticated UE gets normal protection; otherwise the
session is unauthenticated (NULL algorithms), except that the "IMSI required" policy
rejects a UE without a SUPI (PEI only UEs, clause 10.2.2.1 a). A normal registration is
never served with NULL algorithms. -/
@[req "REQ-33501-10.2.2.2-002" "REQ-33501-10.2.2.2-005" "REQ-33501-10.2.2.2-006" "REQ-33501-10.2.2.2-007"]
def amfRegistrationDecision (pol : EmergencyPolicy) (kind : RegistrationKind) (hasSupi : Bool)
    (auth : AuthState) : EmergencyProtection :=
  match kind with
  | .normal =>
    match auth with
    | .currentContextOnly | .succeeded => .normal
    | _ => .rejected
  | .emergency =>
    match pol with
    | .rejectsEmergency => .rejected
    | .imsiRequiredAuthOptional =>
      match auth with
      | .currentContextOnly | .succeeded => .normal
      | _ => if hasSupi then .nullAlgorithms else .rejected
    | .allUesAllowed =>
      match auth with
      | .currentContextOnly | .succeeded => .normal
      | _ => .nullAlgorithms

/-- NULL algorithms are chosen only for an emergency registration, under a policy that
allows unauthenticated sessions, when the UE is not authenticated. -/
@[req "REQ-33501-10.2.2.2-003" "REQ-33501-10.2.2.2-011" "REQ-33501-10.2.2.2-012" "REQ-33501-10.2.2.1-001"]
theorem null_decision_conditions (pol : EmergencyPolicy) (kind : RegistrationKind)
    (hasSupi : Bool) (auth : AuthState)
    (h : amfRegistrationDecision pol kind hasSupi auth = .nullAlgorithms) :
    kind = .emergency ∧ pol.allowsUnauthenticated = true ∧ auth ≠ .succeeded ∧
      auth ≠ .currentContextOnly := by
  cases pol <;> cases kind <;> cases hasSupi <;> cases auth <;>
    simp [amfRegistrationDecision, EmergencyPolicy.allowsUnauthenticated] at h ⊢

/-- No downgrade of non-emergency registrations: they are never served with NULL algorithms,
whatever the policy and the authentication outcome. -/
theorem normal_registration_never_null (pol : EmergencyPolicy) (hasSupi : Bool)
    (auth : AuthState) : amfRegistrationDecision pol .normal hasSupi auth ≠ .nullAlgorithms := by
  cases auth <;> simp [amfRegistrationDecision]

/-- No downgrade of authenticated UEs: a successful authentication gives normal protection
in every emergency policy that serves emergencies. -/
theorem authenticated_emergency_is_normal (pol : EmergencyPolicy) (hasSupi : Bool)
    (h : pol ≠ .rejectsEmergency) :
    amfRegistrationDecision pol .emergency hasSupi .succeeded = .normal := by
  cases pol <;> first | exact absurd rfl h | rfl

/-- With the "IMSI required" policy, NULL algorithms need a SUPI. -/
theorem imsi_required_null_has_supi (kind : RegistrationKind) (hasSupi : Bool) (auth : AuthState)
    (h : amfRegistrationDecision .imsiRequiredAuthOptional kind hasSupi auth = .nullAlgorithms) :
    hasSupi = true := by
  cases kind <;> cases hasSupi <;> cases auth <;> simp [amfRegistrationDecision] at h ⊢

/-- When the policy serves emergencies, the old one-flag decision `amfEmergency` is the
"all UEs allowed" case. -/
theorem allUes_eq_amfEmergency (hasSupi : Bool) (auth : AuthState) :
    amfRegistrationDecision .allUesAllowed .emergency hasSupi auth = amfEmergency true auth := by
  cases auth <;> rfl

/-- UE side of clause 10.2.2.2 a): an SMC selecting a non-NULL integrity algorithm is
processed as usual; one selecting NEA0 and NIA0 is accepted only when the UE has the
intent of an unauthenticated emergency session or has one in progress. An SMC mixing NIA0
with a ciphering algorithm other than NEA0 is not covered by the text; it is refused here. -/
@[req "REQ-33501-10.2.2.2-004" "REQ-33501-10.2.2.2-008" "REQ-33501-10.2.2.2-009" "REQ-33501-10.2.1.3-010"]
def ueAcceptsSmc (emergencyIntentOrSession : Bool) (nea nia : Nat) : Bool :=
  if nia = 0 then emergencyIntentOrSession && decide (nea = 0) else true

theorem ue_refuses_null_without_intent (nea : Nat) : ueAcceptsSmc false nea 0 = false := by
  simp [ueAcceptsSmc]

/-- When the AMF selects NULL algorithms for a UE that sent an emergency registration, the UE
accepts them (it knows its own intent). -/
theorem ue_accepts_null_choice (pol : EmergencyPolicy) (hasSupi : Bool) (auth : AuthState)
    (announced : Nat × Nat) (nea nia : Nat)
    (h : amfRegistrationDecision pol .emergency hasSupi auth = .nullAlgorithms)
    (h2 : emergencyNasAlgs (amfRegistrationDecision pol .emergency hasSupi auth) announced
      = some (nea, nia)) :
    ueAcceptsSmc true nea nia = true := by
  rw [h] at h2
  simp [emergencyNasAlgs] at h2
  obtain ⟨rfl, rfl⟩ := h2
  rfl

/-- Context storage after an SMC (clause 10.2.2.1): after NEA0 and NIA0 the stored native
context is marked invalid and the current context is not written; otherwise nothing changes
and writing is allowed. Result: (stored native context valid, writing allowed). -/
@[req "REQ-33501-10.2.2.1-003" "REQ-33501-10.2.2.1-004" "REQ-33501-10.2.2.2-010" "REQ-33501-10.2.2.2-001"]
def afterSmcStorage (nea nia : Nat) (storedValid : Bool) : Bool × Bool :=
  if nea = 0 ∧ nia = 0 then (false, false) else (storedValid, true)

theorem null_smc_invalidates_stored (v : Bool) : afterSmcStorage 0 0 v = (false, false) := by
  simp [afterSmcStorage]

theorem non_null_smc_keeps_stored (nea nia : Nat) (v : Bool) (h : nia ≠ 0) :
    afterSmcStorage nea nia v = (v, true) := by
  simp [afterSmcStorage, h]

/-- UP security policy sent by the SMF to the gNB: for an unauthenticated emergency call
neither UP confidentiality nor UP integrity is needed (clause 10.2.2.2, last paragraph);
otherwise the configured policy is used unchanged. -/
inductive EmergencyUpPolicy where
  | required
  | preferred
  | notNeeded
  deriving DecidableEq, Repr

@[req "REQ-33501-10.2.2.2-013" "REQ-33501-10.2.2.2-014"]
def emergencyUpPolicy (unauthenticatedCall : Bool) (configured : EmergencyUpPolicy) : EmergencyUpPolicy :=
  if unauthenticatedCall then .notNeeded else configured

theorem authenticated_up_policy_unchanged (c : EmergencyUpPolicy) : emergencyUpPolicy false c = c := rfl

theorem unauthenticated_up_not_needed (c : EmergencyUpPolicy) : emergencyUpPolicy true c = .notNeeded := rfl

/-! ### Tests -/

#guard amfRegistrationDecision .imsiRequiredAuthOptional .emergency false .noVector == .rejected
#guard amfRegistrationDecision .imsiRequiredAuthOptional .emergency true .failedAtUe == .nullAlgorithms
#guard amfRegistrationDecision .allUesAllowed .emergency false .noVector == .nullAlgorithms
#guard amfRegistrationDecision .rejectsEmergency .emergency true .succeeded == .rejected
#guard amfRegistrationDecision .allUesAllowed .normal true .failedAtNetwork == .rejected
#guard amfRegistrationDecision .allUesAllowed .emergency true .succeeded == .normal
#guard ueAcceptsSmc false 0 0 == false
#guard ueAcceptsSmc true 0 0 == true
#guard ueAcceptsSmc false 2 2 == true
#guard afterSmcStorage 0 0 true == (false, false)
#guard afterSmcStorage 1 1 true == (true, true)

end FiveGLean.TS33501
